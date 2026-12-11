-- trureturing-ref: 3bedf2870aacc6e7f17353444aadaa49fb73157c
import Target
import D5.S3.QuadraticForms.JenzerPermutedRotorLoopAlgebra

private theorem qNonsingular : (QuadraticMap.associated Q05).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_associated_iff, QuadraticMap.nondegenerate_iff_radical_eq_bot]
  unfold Q05
  rw [QuadraticForm.radical_weightedSumSquares]
  simp [Pi.spanSubset]

private theorem qSingle (i : Fin 5) : Q05 (Pi.single i 1) = -1 := by
  simp [Q05, Pi.single_apply]

private theorem qSingle_ortho {i j : Fin 5} (h : i ≠ j) :
    Q05.IsOrtho (Pi.single i 1) (Pi.single j 1) := by
  rw [QuadraticMap.isOrtho_def]
  simp only [Q05, QuadraticMap.weightedSumSquares_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k
    simp [h]
  · by_cases hj : k = j
    · subst k
      simp [Ne.symm h]
    · simp [hi, hj]

private theorem generator_square (i : Fin 5) : e05 i * e05 i = -1 := by
  rw [e05, CliffordAlgebra.ι_sq_scalar, qSingle]
  simp

private theorem generator_swap {i j : Fin 5} (h : i ≠ j) :
    e05 i * e05 j = -(e05 j * e05 i) :=
  CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (qSingle_ortho h)

private theorem bivector_reduce (i j : Fin 4) :
    B4 i * B4 j = e05 i.succ * e05 j.succ := by
  have hn : i.succ ≠ (0 : Fin 5) := fun h => by
    have := congrArg Fin.val h
    simp at this
  unfold B4
  calc
    (e05 0 * e05 i.succ) * (e05 0 * e05 j.succ) =
        e05 0 * (e05 i.succ * e05 0) * e05 j.succ := by noncomm_ring
    _ = e05 i.succ * e05 j.succ := by
      rw [generator_swap hn, mul_neg, ← mul_assoc, generator_square]
      simp

private theorem bivector_square (i : Fin 4) : B4 i * B4 i = -1 :=
  (bivector_reduce i i).trans (generator_square i.succ)

private theorem bivector_swap {i j : Fin 4} (h : i ≠ j) :
    B4 i * B4 j = -(B4 j * B4 i) := by
  rw [bivector_reduce, bivector_reduce]
  exact generator_swap (fun hz => h (Fin.succ_injective _ hz))

private theorem generator_bivector (i : Fin 4) : IsBivector Q05 (B4 i) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let v : Fin 5 → ℝ := Pi.single 0 1
  let w : Fin 5 → ℝ := Pi.single i.succ 1
  have hn : (0 : Fin 5) ≠ i.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  have ho : (QuadraticMap.associated (-Q05)) v w = 0 := by
    have eqn : (QuadraticMap.associated (-Q05)) v w = -((QuadraticMap.associated Q05) v w) :=
      congrArg (fun b : LinearMap.BilinForm ℝ (Fin 5 → ℝ) => b v w)
        (map_neg (QuadraticMap.associated (R := ℝ) (M := Fin 5 → ℝ)) Q05)
    rw [eqn, neg_eq_zero]
    exact (QuadraticMap.associated_isOrtho (Q := Q05)).mpr (qSingle_ortho hn)
  unfold IsBivector B4 e05
  change CliffordAlgebra.changeForm (CliffordAlgebra.changeForm.associated_neg_proof (Q := Q05))
    (CliffordAlgebra.ι Q05 v * CliffordAlgebra.ι Q05 w) ∈ ⋀[ℝ]^2 (Fin 5 → ℝ)
  rw [CliffordAlgebra.changeForm_ι_mul_ι, ho, map_zero, sub_zero]
  rw [ExteriorAlgebra.exteriorPower, pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

private abbrev BladeWord := List (Fin 4)

private noncomputable def blade (indices : BladeWord) : CliffordAlgebra Q05 :=
  (indices.map B4).prod

private noncomputable def signedBlade (sign : Bool) (indices : BladeWord) : CliffordAlgebra Q05 :=
  if sign then -(blade indices) else blade indices

private def prependIndex (i : Fin 4) : BladeWord → Bool × BladeWord
  | [] => (false, [i])
  | j :: js =>
    if i < j then (false, i :: j :: js)
    else if i = j then (true, js)
    else let (negate, tail) := prependIndex i js
         (!negate, j :: tail)

private theorem prependIndex_eval (i : Fin 4) (js : BladeWord) :
    B4 i * blade js = signedBlade (prependIndex i js).1 (prependIndex i js).2 := by
  induction js with
  | nil => simp [prependIndex, signedBlade, blade]
  | cons j js ih =>
    by_cases hlt : i < j
    · simp [prependIndex, hlt, signedBlade, blade]
    · by_cases he : i = j
      · subst j
        simp [prependIndex, signedBlade, blade, ← mul_assoc, bivector_square]
      · rw [show prependIndex i (j :: js) =
          (!(prependIndex i js).1, j :: (prependIndex i js).2) by simp [prependIndex, hlt, he]]
        change B4 i * (B4 j * blade js) = _
        rw [← mul_assoc, bivector_swap he, neg_mul, mul_assoc, ih]
        cases (prependIndex i js).1 <;> simp [signedBlade, blade]

private noncomputable def evalTerm (term : ℤ × BladeWord) : CliffordAlgebra Q05 :=
  term.1 • blade term.2

private noncomputable def evalExpansion (terms : List (ℤ × BladeWord)) : CliffordAlgebra Q05 :=
  (terms.map evalTerm).sum

private def accumulateTerm (term : ℤ × BladeWord) :
    List (ℤ × BladeWord) → List (ℤ × BladeWord)
  | [] => [term]
  | existing :: rest =>
    if existing.2 = term.2 then (term.1 + existing.1, existing.2) :: rest
    else existing :: accumulateTerm term rest

private theorem accumulateTerm_eval (term : ℤ × BladeWord) (terms : List (ℤ × BladeWord)) :
    evalExpansion (accumulateTerm term terms) = evalTerm term + evalExpansion terms := by
  induction terms with
  | nil => simp [evalExpansion, accumulateTerm]
  | cons existing rest ih =>
    by_cases h : existing.2 = term.2
    · simp [evalExpansion, accumulateTerm, h, evalTerm, add_smul, add_assoc]
    · simp only [evalExpansion, accumulateTerm, h, ite_false, List.map_cons, List.sum_cons]
      rw [show (List.map evalTerm (accumulateTerm term rest)).sum =
          evalTerm term + (List.map evalTerm rest).sum from ih]
      abel

private def prependTerm (sign : ℤ) (i : Fin 4) (term : ℤ × BladeWord) : ℤ × BladeWord :=
  let (negate, word) := prependIndex i term.2
  (sign * (if negate then -term.1 else term.1), word)

private theorem prependTerm_eval (sign : ℤ) (i : Fin 4) (term : ℤ × BladeWord) :
    evalTerm (prependTerm sign i term) = (sign • B4 i) * evalTerm term := by
  rcases term with ⟨coef, word⟩
  have h := prependIndex_eval i word
  have smul_eval :
      ((sign • B4 i) * (coef • blade word)) = sign • coef • (B4 i * blade word) := by
    rw [smul_mul_assoc, mul_smul_comm]
  change evalTerm (prependTerm sign i (coef, word)) = (sign • B4 i) * (coef • blade word)
  rw [smul_eval, h]
  cases hs : (prependIndex i word).1 <;>
    simp [prependTerm, evalTerm, signedBlade, hs, mul_smul]

private def multiplyByFactor (sign : ℤ) (i : Fin 4) :
    List (ℤ × BladeWord) → List (ℤ × BladeWord)
  | [] => []
  | term :: rest => accumulateTerm (prependTerm sign i term)
      (accumulateTerm term (multiplyByFactor sign i rest))

private theorem multiplyByFactor_eval (sign : ℤ) (i : Fin 4) (terms : List (ℤ × BladeWord)) :
    evalExpansion (multiplyByFactor sign i terms) =
      (1 + sign • B4 i) * evalExpansion terms := by
  induction terms with
  | nil => simp [multiplyByFactor, evalExpansion]
  | cons term rest ih =>
    simp only [multiplyByFactor, accumulateTerm_eval, prependTerm_eval, ih]
    change (sign • B4 i) * evalTerm term +
      (evalTerm term + (1 + sign • B4 i) * evalExpansion rest) =
      (1 + sign • B4 i) * (evalTerm term + evalExpansion rest)
    simp only [mul_add, add_mul, one_mul]
    abel

private def expandFactors : List (ℤ × Fin 4) → List (ℤ × BladeWord)
  | [] => [(1, [])]
  | (s, i) :: rest => multiplyByFactor s i (expandFactors rest)

private theorem expandFactors_eval (factors : List (ℤ × Fin 4)) :
    evalExpansion (expandFactors factors) =
      (factors.map (fun (s, i) => 1 + s • B4 i)).prod := by
  induction factors with
  | nil => simp [expandFactors, evalExpansion, evalTerm, blade]
  | cons term rest ih =>
    obtain ⟨s, i⟩ := term
    simp only [expandFactors, multiplyByFactor_eval, ih, List.map_cons, List.prod_cons]

private abbrev loopFactors : List (ℤ × Fin 4) :=
  [(1, 0), (1, 1), (1, 2), (1, 3), (-1, 0), (-1, 1), (-1, 2), (-1, 3)]

private theorem blade_sorted_as_sort (word : BladeWord) (h : word.Pairwise (· < ·)) :
    word.toFinset.sort (· ≤ ·) = word := by
  have hnodup : word.Nodup := h.imp (fun hlt => ne_of_lt hlt)
  apply List.Perm.eq_of_pairwise' (r := fun x y : Fin 4 => x ≤ y)
  · exact Finset.pairwise_sort _ _
  · exact h.imp (fun hlt => le_of_lt hlt)
  · exact List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) hnodup
      (Finset.sort_toFinset _ _)

open D5.S3.QuadraticForms.JenzerPermutedRotorLoopAlgebra in
private theorem bladePairScalar (a b : BladeWord) (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) :
    scal Q05 (blade a * blade b) =
      if a = b then (-1 : ℝ) ^ ((a.length + 1).choose 2) else 0 := by
  classical
  let traceMap : CliffordAlgebra Q05 →ₗ[ℝ] ℝ :=
    (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ (Fin 5 → ℝ) →ₐ[ℝ] ℝ).toLinearMap.comp
      (@CliffordAlgebra.equivExterior ℝ _ _ _ _ Q05 (invertibleOfNonzero two_ne_zero)).toLinearMap
  have hcyc (x y) : traceMap (x * y) = traceMap (y * x) :=
    NativeBridge.scalar_cyclic Q05 x y
  by_cases he : a = b
  · subst b
    have hsq (i j : Fin 4) (h : i ≠ j) := bivector_swap h
    rw [ite_eq_left rfl]
    change scal Q05 ((a.map B4).prod * (a.map B4).prod) = _
    rw [TraceSupport.anticommuting_list_square B4 bivector_square hsq a
      (ha.imp (fun hlt => ne_of_lt hlt))]
    change traceMap (_ • (1 : CliffordAlgebra Q05)) = _
    rw [map_smul]
    simp [traceMap, CliffordAlgebra.equivExterior]
  · rw [ite_eq_right he]
    have hne : a.toFinset ≠ b.toFinset := by
      intro heq
      apply he
      rw [← blade_sorted_as_sort a ha, ← blade_sorted_as_sort b hb, heq]
    have hin (i j : Fin 4) (h : i ≠ j) := bivector_swap h
    have h := TraceSupport.tracial_off_diagonal_zero traceMap hcyc B4 bivector_square
      hin a.toFinset b.toFinset hne (by norm_num)
    rw [blade_sorted_as_sort a ha, blade_sorted_as_sort b hb] at h
    exact h

private def traceOfWords (a b : BladeWord) : ℤ :=
  if a = b then (-1) ^ ((a.length + 1).choose 2) else 0

private theorem traceOfWords_eq (a b : BladeWord) (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) :
    scal Q05 (blade a * blade b) = (traceOfWords a b : ℝ) := by
  rw [bladePairScalar a b ha hb]
  unfold traceOfWords
  split <;> simp

private noncomputable def rotorTrace : CliffordAlgebra Q05 →ₗ[ℝ] ℝ :=
  (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ (Fin 5 → ℝ) →ₐ[ℝ] ℝ).toLinearMap.comp
    (@CliffordAlgebra.equivExterior ℝ _ _ _ _ Q05 (invertibleOfNonzero two_ne_zero)).toLinearMap

private theorem traceTerm_mul (x y : ℤ × BladeWord)
    (hx : x.2.Pairwise (· < ·)) (hy : y.2.Pairwise (· < ·)) :
    rotorTrace (evalTerm x * evalTerm y) = ((x.1 * y.1 * traceOfWords x.2 y.2 : ℤ) : ℝ) := by
  have heq : evalTerm x * evalTerm y = x.1 • y.1 • (blade x.2 * blade y.2) := by
    unfold evalTerm
    rw [smul_mul_assoc, mul_smul_comm]
  rw [heq, map_zsmul, map_zsmul]
  change x.1 • y.1 • scal Q05 (blade x.2 * blade y.2) = _
  rw [traceOfWords_eq _ _ hx hy]
  simp [mul_assoc]

private theorem traceTerm_times_expansion (x : ℤ × BladeWord) (xs : List (ℤ × BladeWord))
    (hx : x.2.Pairwise (· < ·)) (hxs : ∀ y ∈ xs, y.2.Pairwise (· < ·)) :
    rotorTrace (evalTerm x * evalExpansion xs) =
      (((xs.map fun y => x.1 * y.1 * traceOfWords x.2 y.2).sum : ℤ) : ℝ) := by
  induction xs with
  | nil => simp [evalExpansion]
  | cons y ys ih =>
    change rotorTrace (evalTerm x * (evalTerm y + evalExpansion ys)) = _
    simp only [mul_add, map_add, List.map_cons, List.sum_cons, Int.cast_add]
    rw [traceTerm_mul _ _ hx (hxs y (by simp)), ih (fun y hy => hxs y (by simp [hy]))]

private def traceExpansionProduct (xs ys : List (ℤ × BladeWord)) : ℤ :=
  (xs.map fun x => (ys.map fun y => x.1 * y.1 * traceOfWords x.2 y.2).sum).sum

private theorem traceExpansionProduct_eq (xs ys : List (ℤ × BladeWord))
    (hxs : ∀ x ∈ xs, x.2.Pairwise (· < ·)) (hys : ∀ y ∈ ys, y.2.Pairwise (· < ·)) :
    rotorTrace (evalExpansion xs * evalExpansion ys) = (traceExpansionProduct xs ys : ℝ) := by
  induction xs with
  | nil => simp [evalExpansion, traceExpansionProduct]
  | cons x xs ih =>
    change rotorTrace ((evalTerm x + evalExpansion xs) * evalExpansion ys) = _
    simp only [add_mul, map_add, traceExpansionProduct, List.map_cons, List.sum_cons, Int.cast_add]
    rw [traceTerm_times_expansion x ys (hxs x (by simp)) hys]
    have hrest := ih (fun y hy => hxs y (by simp [hy]))
    exact congrArg (_ + ·) hrest

private theorem expandedLoop_sorted (x : ℤ × BladeWord) (hx : x ∈ expandFactors loopFactors) :
    x.2.Pairwise (· < ·) := by
  have h : (expandFactors loopFactors).all (fun t => decide (t.2.Pairwise (· < ·))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) x hx)

private theorem unscaledLoopTrace : scal Q05 (evalExpansion (expandFactors loopFactors)) = -4 := by
  have hs : evalExpansion [(1, [])] = 1 := by simp [evalExpansion, evalTerm, blade]
  have h := traceExpansionProduct_eq (expandFactors loopFactors) [(1, [])]
    expandedLoop_sorted (by simp)
  rw [hs, mul_one] at h
  change rotorTrace (evalExpansion (expandFactors loopFactors)) = _
  rw [h]
  have he : traceExpansionProduct (expandFactors loopFactors) [(1, [])] = -4 := by decide
  rw [he]
  norm_num

private theorem unscaledLoopSquareTrace :
    scal Q05 (evalExpansion (expandFactors loopFactors) * evalExpansion (expandFactors loopFactors)) = -64 := by
  change rotorTrace _ = _
  rw [traceExpansionProduct_eq _ _ expandedLoop_sorted expandedLoop_sorted]
  have he : traceExpansionProduct (expandFactors loopFactors) (expandFactors loopFactors) = -64 := by decide
  rw [he]
  norm_num

private theorem reverse_B4 (i : Fin 4) : CliffordAlgebra.reverse (B4 i) = -B4 i := by
  have hn : i.succ ≠ (0 : Fin 5) := fun h => by
    have := congrArg Fin.val h
    simp at this
  change CliffordAlgebra.reverse (e05 0 * e05 i.succ) = _
  rw [CliffordAlgebra.reverse.map_mul]
  have h (j : Fin 5) : CliffordAlgebra.reverse (e05 j) = e05 j :=
    CliffordAlgebra.reverse_ι _
  rw [h, h, generator_swap hn]
  rfl

private theorem loop_as_expansion (c : ℝ) :
    loop (fun i => algebraMap ℝ _ c + c • B4 i) (Equiv.refl (Fin 4)) =
      c ^ 8 • evalExpansion (expandFactors loopFactors) := by
  have forward (i : Fin 4) : algebraMap ℝ _ c + c • B4 i = c • (1 + B4 i) := by
    rw [smul_add, Algebra.algebraMap_eq_smul_one]
  have backward (i : Fin 4) :
      CliffordAlgebra.reverse (algebraMap ℝ _ c + c • B4 i) = c • (1 + (-1 : ℤ) • B4 i) := by
    rw [forward, map_smul, map_add, CliffordAlgebra.reverse.map_one, reverse_B4]
    simp
  unfold loop
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Equiv.refl_apply]
  rw [backward, backward, backward, backward]
  simp only [forward]
  rw [expandFactors_eval]
  simp only [loopFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    one_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  rw [show c * c * c * c * (c * c * c * c) = c ^ 8 by ring]
  have h1 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := by decide
  have h2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := by decide
  have h3 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  simp only [h1, h2, h3, mul_assoc]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨qNonsingular, generator_bivector, bivector_square, fun _ _ => bivector_swap, ?_⟩
  dsimp only
  let c : ℝ := 1 / Real.sqrt 2
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc8 : c ^ 8 = 1 / 16 := by
    rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, hc]
    norm_num
  let R := loop (fun i => algebraMap ℝ _ c + c • B4 i) (Equiv.refl (Fin 4))
  change c ^ 2 + c ^ 2 = 1 ∧ scal Q05 R = -1 / 4 ∧ scal Q05 (R ^ 2) = -1 / 4 ∧
    scal Q05 (R ^ 2) ≠ 2 * (scal Q05 R) ^ 2 - 1
  have hR : R = (1 / 16 : ℝ) • evalExpansion (expandFactors loopFactors) :=
    (loop_as_expansion c).trans (by rw [hc8])
  have hs : scal Q05 R = -1 / 4 := by
    rw [hR]
    change rotorTrace (_ • _) = _
    rw [map_smul]
    change (1 / 16 : ℝ) * scal Q05 (evalExpansion (expandFactors loopFactors)) = _
    rw [unscaledLoopTrace]
    norm_num
  have ht : scal Q05 (R ^ 2) = -1 / 4 := by
    rw [hR, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
    change rotorTrace (_ • _) = _
    rw [map_smul]
    change (1 / 16 : ℝ) * (1 / 16 : ℝ) * scal Q05
      (evalExpansion (expandFactors loopFactors) * evalExpansion (expandFactors loopFactors)) = _
    rw [unscaledLoopSquareTrace]
    norm_num
  rw [hc, hs, ht]
  norm_num
