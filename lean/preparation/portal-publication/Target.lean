import Mathlib

-- Scalar part t(x) = <x>_0 (note.tex §1): grade-0 component under the canonical
-- (Chevalley) linear isomorphism Cl(V,q) ≃ ⋀V.
noncomputable def scal {V : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (x : CliffordAlgebra Q) : ℝ :=
  ExteriorAlgebra.algebraMapInv (@CliffordAlgebra.equivExterior ℝ _ V _ _ Q
    (invertibleOfNonzero two_ne_zero) x)

-- "bivector": an element of grade 2.
def IsBivector {V : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (x : CliffordAlgebra Q) : Prop :=
  @CliffordAlgebra.equivExterior ℝ _ V _ _ Q (invertibleOfNonzero two_ne_zero) x ∈ ⋀[ℝ]^2 V

-- Θ_k(τ) = (U_1 ⋯ U_k)(Ũ_{τ(1)} ⋯ Ũ_{τ(k)}), with ~ the Clifford reversion (note.tex §1).
noncomputable def loop {V : Type} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
    {k : ℕ} (U : Fin k → CliffordAlgebra Q) (τ : Equiv.Perm (Fin k)) : CliffordAlgebra Q :=
  (List.ofFn U).prod * (List.ofFn (fun j => CliffordAlgebra.reverse (U (τ j)))).prod

-- Cl_{0,5}: V = ℝ^5 with q(v) = -Σ v_i^2, basis e_0,…,e_4 with e_i^2 = -1.
noncomputable def Q05 : QuadraticForm ℝ (Fin 5 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 5 => (-1 : ℝ))

noncomputable def e05 (i : Fin 5) : CliffordAlgebra Q05 :=
  CliffordAlgebra.ι Q05 (Pi.single i 1)

-- B_i = e_0 e_i, 1 ≤ i ≤ 4 (indexed here by i : Fin 4 ↦ e_0 e_{i+1}).
noncomputable def B4 (i : Fin 4) : CliffordAlgebra Q05 := e05 0 * e05 i.succ

-- Four-factor obstruction: the family satisfies all hypotheses of Corollary (powers) except
-- k ≤ 3, yet with c_i = s_i = 1/√2 and identity return order, R = Θ_4(id) has
-- t(R) = -1/4 and t(R^2) = -1/4 ≠ T_2(-1/4) = -7/8.
def wishpool_target_prop : Prop :=
  (QuadraticMap.associated Q05).Nondegenerate ∧
  (∀ i, IsBivector Q05 (B4 i)) ∧ (∀ i, B4 i * B4 i = -1) ∧
  (∀ i j, i ≠ j → B4 i * B4 j = -(B4 j * B4 i)) ∧
  (let c : ℝ := 1 / Real.sqrt 2
   let s : ℝ := 1 / Real.sqrt 2
   let R := loop (fun i => algebraMap ℝ _ c + s • B4 i) (Equiv.refl (Fin 4))
   c ^ 2 + s ^ 2 = 1 ∧ scal Q05 R = -1 / 4 ∧ scal Q05 (R ^ 2) = -1 / 4 ∧
   scal Q05 (R ^ 2) ≠ 2 * (scal Q05 R) ^ 2 - 1)
