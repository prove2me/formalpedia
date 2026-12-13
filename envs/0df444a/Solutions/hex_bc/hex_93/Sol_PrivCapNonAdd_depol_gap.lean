-- Prove2me | solution 1 for PrivCapNonAdd.depol_gap
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T19:37:40.652872+00:00
-- url     : https://prove2.me/submissions/f8552449-54bd-4d12-b79b-a0fd3b798772

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples
import Theorems.hex_43.hex_51.Thm_PrivCapNonAdd_depol_capC_eq

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

/-!
# Proof of `PrivCapNonAdd.depol_gap`

For the `d`-dimensional depolarizing channel `𝒟_q(ρ) = (1 - q) ρ + (q / d) I_d` (`q ∈ [0, 1]`),
`QE (𝒟_q) - C (𝒟_q) → binEntropy q / 2` as `d → ∞`.
-/

/-! ## Section 1: Spectral, entropy, and depolarizing channel helpers -/

private lemma posSemidef_sum {ι α : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma kron_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma unitary_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma negMulLog_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + Real.negMulLog a * b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [Real.negMulLog, Real.log_mul ha0 hb0]; ring

private lemma herm_spectral {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hA.spectral_theorem

private lemma inner_eigenvector_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {v : EuclideanSpace ℂ α} {μ : ℝ}
    (hv : A *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) {k : α} (hk : hA.eigenvalues k ≠ μ) :
    hA.eigenvectorBasis.repr v k = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  have hL : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (μ : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hv]; exact inner_smul_right _ _ _
  have hself : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp)) v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ v.ofLp) ⬝ᵥ star (hA.eigenvectorBasis k).ofLp =
      v.ofLp ⬝ᵥ star (A *ᵥ (hA.eigenvectorBasis k).ofLp)
    have hstar : star (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        star (hA.eigenvectorBasis k).ofLp ᵥ* A := by
      ext x
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hhy := congr_fun (congr_fun hA.eq y) x
      simp only [Matrix.conjTranspose_apply] at hhy
      rw [hhy, mul_comm]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
  have hR : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (hA.eigenvalues k : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hself]
    have heq : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        (hA.eigenvalues k : ℂ) • hA.eigenvectorBasis k := by
      ext x; simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun (hA.mulVec_eigenvectorBasis k) x
    rw [heq, inner_smul_left]; simp
  have hsub : inner ℂ (hA.eigenvectorBasis k) v * ((hA.eigenvalues k : ℂ) - (μ : ℂ)) = 0 := by
    linear_combination hR.symm.trans hL
  exact (mul_eq_zero.mp hsub).resolve_right fun hc => hk (Complex.ofReal_injective (sub_eq_zero.mp hc))

private lemma cfc_mulVec_of_eig {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : α → ℂ} {μ : ℝ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    cfc f A *ᵥ v = (f μ : ℂ) • v := by
  let w : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hcfc_eb : ∀ k, cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp =
      (f (hA.eigenvalues k) : ℂ) • (hA.eigenvectorBasis k).ofLp := fun k => by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec]
    have hu : (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (hA.eigenvectorBasis k).ofLp = Pi.single k 1 := by
      ext r
      have := congr_fun (congr_fun (unitary_conjTranspose_mul hA.eigenvectorUnitary.2) r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [mul_comm]; rfl
  have hw : w.ofLp = ∑ k, hA.eigenvectorBasis.repr w k • (hA.eigenvectorBasis k).ofLp := by
    ext x; simpa using congr_fun (congr_arg WithLp.ofLp (hA.eigenvectorBasis.sum_repr w).symm) x
  calc cfc f A *ᵥ v = cfc f A *ᵥ w.ofLp := rfl
    _ = ∑ k, hA.eigenvectorBasis.repr w k • (cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
        rw [hw, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_smul _ _ _
    _ = ∑ k, hA.eigenvectorBasis.repr w k • ((f μ : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : hA.eigenvalues k = μ
        · rw [hcfc_eb k, hk]
        · rw [inner_eigenvector_eq_zero hA hv hk, zero_smul, zero_smul]
    _ = (f μ : ℂ) • w.ofLp := by
        rw [hw, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = (f μ : ℂ) • v := rfl

private lemma cfc_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  let A : Matrix α α ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
  have hcol : ∀ j, cfc f A *ᵥ (fun i => U i j) = (f (d j) : ℂ) • (fun i => U i j) := fun j => by
    refine cfc_mulVec_of_eig hA f ?_
    simp only [A, ← Matrix.mulVec_mulVec]
    have hu : Uᴴ *ᵥ (fun i => U i j) = Pi.single j 1 := by
      ext r
      have := congr_fun (congr_fun hUhU r) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    exact mul_comm _ _
  have heqU : cfc f A * U = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
    ext i j
    have h1 := congr_fun (hcol j) i
    have h2 : (U * Matrix.diagonal (fun k => (f (d k) : ℂ))) i j = (f (d j) : ℂ) * U i j := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]; · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h2]; exact h1
  calc cfc f A = cfc f A * U * Uᴴ := by rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by rw [heqU]

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    unitary_conjTranspose_mul hX.eigenvectorUnitary.2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) :
    entropy (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) = shannon d := by
  unfold entropy shannon
  rw [cfc_conj_diag U hU d Real.negMulLog, Matrix.trace_mul_cycle,
    unitary_conjTranspose_mul hU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_diagonal_real {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    entropy (Matrix.diagonal (fun i => (d i : ℂ))) = shannon d := by
  have h1 : (1 : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ := by simp
  simpa using entropy_conj_diag 1 h1 d

private lemma entropy_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    (U : Ud α) (X : Matrix α α ℂ) :
    entropy ((U : Matrix α α ℂ) * X * (U : Matrix α α ℂ)ᴴ) = entropy X := by
  have hUUh : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := unitary_mul_conjTranspose U.2
  have hUhU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := unitary_conjTranspose_mul U.2
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => (U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ
      invFun := fun M => (U : Matrix α α ℂ)ᴴ * M * (U : Matrix α α ℂ)
      left_inv := fun M => by simp only [← Matrix.mul_assoc, hUhU, Matrix.one_mul]; rw [Matrix.mul_assoc, hUhU, Matrix.mul_one]
      right_inv := fun M => by simp only [← Matrix.mul_assoc, hUUh, Matrix.one_mul]; rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
      map_mul' := fun A B => by
        calc (U : Matrix α α ℂ) * (A * B) * (U : Matrix α α ℂ)ᴴ
            = (U : Matrix α α ℂ) * A * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * B *
                (U : Matrix α α ℂ)ᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
          _ = _ := by simp [Matrix.mul_assoc]
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by simp
      map_star' := fun M => by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 = _
  rw [hcfc]
  change (Matrix.trace ((U : Matrix α α ℂ) * cfc Real.negMulLog X * (U : Matrix α α ℂ)ᴴ)).re / Real.log 2 = _
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 = _
  rw [hcfc]; congr 2; exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private lemma entropy_bounds_of_density {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    0 ≤ entropy ρ ∧ entropy ρ ≤ Real.logb 2 (Fintype.card α) := by
  have hH := hρ.1.isHermitian
  rw [entropy_hermitian_eq_shannon hH]
  unfold shannon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ i : α, hH.eigenvalues i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hρ.1.eigenvalues_nonneg
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hnn i)
      (by rw [← hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))) hlog2.le
  · have hcard_pos : 0 < Fintype.card α := by
      by_contra h
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
      simp at hsum
    have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := hH.eigenvalues)
      (fun _ _ => inv_nonneg.mpr hN.le) (by simp [hN.ne']) (fun i _ => hnn i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
    have hmul : ∑ i : α, Real.negMulLog (hH.eigenvalues i) ≤ Real.log (Fintype.card α) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h1
      have hrhs : (Fintype.card α : ℝ) * Real.negMulLog ((Fintype.card α : ℝ)⁻¹) =
          Real.log (Fintype.card α) := by simp only [Real.negMulLog, Real.log_inv]; field_simp [hN.ne']
      linarith
    rw [Real.logb]; exact div_le_div_of_nonneg_right hmul hlog2.le

private lemma entropy_sum_blockDiag {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {B : Matrix β β ℂ} (hB : B.IsHermitian) :
    entropy (Matrix.fromBlocks A 0 0 B) = entropy A + entropy B := by
  let UA : Matrix α α ℂ := hA.eigenvectorUnitary
  let UB : Matrix β β ℂ := hB.eigenvectorUnitary
  let U : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks UA 0 0 UB
  have hU_mem : U ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hUA : UA * UAᴴ = 1 := unitary_mul_conjTranspose hA.eigenvectorUnitary.2
    have hUB : UB * UBᴴ = 1 := unitary_mul_conjTranspose hB.eigenvectorUnitary.2
    simp [U, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hUA, hUB, Matrix.fromBlocks_one]
  let d : α ⊕ β → ℝ := Sum.elim hA.eigenvalues hB.eigenvalues
  have hdiag : Matrix.fromBlocks A 0 0 B = U * Matrix.diagonal (fun x => (d x : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun x : α ⊕ β => (d x : ℂ)) =
        Matrix.fromBlocks (Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)) 0 0
          (Matrix.diagonal fun j => (hB.eigenvalues j : ℂ)) := by
      ext (i | j) (i' | j') <;> simp [d, Matrix.diagonal_apply]
    have hA' : UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * UAᴴ = A := (herm_spectral hA).symm
    have hB' : UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * UBᴴ = B := (herm_spectral hB).symm
    rw [hd]; simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hA', hB']
  rw [hdiag, entropy_conj_diag U hU_mem, entropy_hermitian_eq_shannon hA, entropy_hermitian_eq_shannon hB]
  unfold shannon; rw [Fintype.sum_sum_type, add_div]; rfl

private lemma entropy_rankOne_add_scalar {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (v : α → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropy ((a : ℂ) • vecMulVec v (star v) + (b : ℂ) • (1 : Matrix α α ℂ)) =
      (Real.negMulLog (a + b) + ((Fintype.card α - 1 : ℕ) : ℝ) * Real.negMulLog b) / Real.log 2 := by
  let P : Matrix α α ℂ := vecMulVec v (star v)
  have hnormC : ∑ k, star (v k) * v k = 1 := by
    have : ∀ k, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
    simp_rw [this, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hP_tr : Matrix.trace P = 1 := by
    simp only [P, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
    simpa [mul_comm] using hnormC
  have hP2 : P * P = P := by
    ext i j; simp only [P, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ k, (v i * star (v k)) * (v k * star (v j)) = (∑ k, star (v k) * v k) * (v i * star (v j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hnormC, one_mul]
  let X : Matrix α α ℂ := (a : ℂ) • P + (b : ℂ) • 1
  have hH : X.IsHermitian := ((Matrix.posSemidef_vecMulVec_self_star v).smul (a := (a : ℂ)) (by exact_mod_cast ha) |>.add
    ((Matrix.PosSemidef.one (n := α) (R := ℂ)).smul (a := (b : ℂ)) (by exact_mod_cast hb))).isHermitian
  change entropy X = _
  rw [entropy_hermitian_eq_shannon hH]; unfold shannon; congr 1
  by_cases ha0 : a = 0
  · have hXb : X = (b : ℂ) • 1 := by simp [X, ha0]
    have heig : ∀ i, hH.eigenvalues i = b := fun i => by
      have hev : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis i
      have h1 : X *ᵥ (hH.eigenvectorBasis i).ofLp = (b : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        conv_lhs => arg 1; rw [hXb]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun hz => by
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        have : hH.eigenvectorBasis i = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      have hsub : ((hH.eigenvalues i : ℂ) - (b : ℂ)) • (hH.eigenvectorBasis i).ofLp = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hev.symm.trans h1
      exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
    simp_rw [heig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha0, zero_add]
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
  · have hpoly : (X - (b : ℂ) • 1) * (X - ((a + b : ℝ) : ℂ) • 1) = 0 := by
      have h1 : X - (b : ℂ) • 1 = (a : ℂ) • P := by simp [X]
      have h2 : X - ((a + b : ℝ) : ℂ) • 1 = (a : ℂ) • (P - 1) := by
        simp only [X, Complex.ofReal_add, add_smul, smul_sub]; abel
      rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, smul_zero, smul_zero]
    have hdich : ∀ i, hH.eigenvalues i = b ∨ hH.eigenvalues i = a + b := fun i => by
      have hev : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis i
      have h0 : ((X - (b : ℂ) • 1) * (X - ((a + b : ℝ) : ℂ) • 1)) *ᵥ (hH.eigenvectorBasis i).ofLp = 0 := by
        rw [hpoly, Matrix.zero_mulVec]
      have hstep : ∀ c : ℂ, (X - c • 1) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((hH.eigenvalues i : ℂ) - c) • (hH.eigenvectorBasis i).ofLp := fun c => by
        rw [Matrix.sub_mulVec, hev, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      rw [← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, hstep, smul_smul] at h0
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun hz => by
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        have : hH.eigenvectorBasis i = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      rcases mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne) with h1 | h2
      · right; exact Complex.ofReal_injective (sub_eq_zero.mp h1)
      · left; exact Complex.ofReal_injective (sub_eq_zero.mp h2)
    let S := Finset.univ.filter fun i => hH.eigenvalues i = a + b
    have hcomp_card : (Finset.univ.filter fun i => ¬ hH.eigenvalues i = a + b).card = Fintype.card α - S.card := by
      have h1 : S.card + (Finset.univ.filter fun i => ¬ hH.eigenvalues i = a + b).card = Fintype.card α := by
        simpa [S, Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i => hH.eigenvalues i = a + b)
      omega
    have hsum_eig : ∑ i, hH.eigenvalues i = a + (Fintype.card α : ℝ) * b := by
      have htr : Matrix.trace X = (a : ℂ) + (Fintype.card α : ℂ) * (b : ℂ) := by
        simp [X, Matrix.trace_add, Matrix.trace_smul, hP_tr, Matrix.trace_one, mul_comm]
      simpa [Complex.re_sum] using congr_arg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans htr)
    have hsplit : ∑ i, hH.eigenvalues i = (S.card : ℝ) * (a + b) + ((Fintype.card α - S.card : ℕ) : ℝ) * b := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hH.eigenvalues i = a + b)]
      congr 1
      · calc ∑ i ∈ S, hH.eigenvalues i = ∑ _i ∈ S, (a + b) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S.card : ℝ) * (a + b) := by simp [mul_add]
      · calc ∑ i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), hH.eigenvalues i
            = ∑ _i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), b :=
              Finset.sum_congr rfl fun i hi => (hdich i).resolve_right (Finset.mem_filter.mp hi).2
          _ = _ := by simp [hcomp_card]
    have hScard : S.card = 1 := by
      rw [hsum_eig, Nat.cast_sub (by simpa using Finset.card_le_univ S)] at hsplit
      have hmul : ((S.card : ℝ) - 1) * a = 0 := by linarith
      exact_mod_cast (by linarith [(mul_eq_zero.mp hmul).resolve_right ha0] : (S.card : ℝ) = 1)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hH.eigenvalues i = a + b)]
    congr 1
    · calc ∑ i ∈ S, Real.negMulLog (hH.eigenvalues i) = ∑ _i ∈ S, Real.negMulLog (a + b) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = Real.negMulLog (a + b) := by simp [hScard]
    · calc ∑ i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), Real.negMulLog (hH.eigenvalues i)
          = ∑ _i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), Real.negMulLog b :=
            Finset.sum_congr rfl fun i hi => by rw [(hdich i).resolve_right (Finset.mem_filter.mp hi).2]
        _ = _ := by simp [hcomp_card, hScard]

private lemma entropy_max_mixed {d : ℕ} (hd : 1 ≤ d) :
    entropy ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = Real.logb 2 d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiag : (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, entropy_diagonal_real]
  unfold shannon Real.negMulLog Real.logb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
  field_simp [hd_pos.ne', hlog2.ne']

private lemma isDensity_max_mixed {d : ℕ} (hd : 1 ≤ d) :
    IsDensity ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul (a := (((d : ℝ)⁻¹ : ℝ) : ℂ))
    (by exact_mod_cast inv_nonneg.mpr hd_pos.le), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hd0]

private lemma depol_out_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    channelOf (krausIso (depolKraus q d)) ρ =
      ((1 - q : ℝ) : ℂ) • ρ + (((q / d : ℝ) : ℂ) * Matrix.trace ρ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1q : (((Real.sqrt (1 - q) : ℝ) : ℂ)) * star (((Real.sqrt (1 - q) : ℝ) : ℂ)) = ((1 - q : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hqd : (((Real.sqrt (q / d) : ℝ) : ℂ)) * star (((Real.sqrt (q / d) : ℝ) : ℂ)) = ((q / d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (div_nonneg hq0 (Nat.cast_nonneg d))
  ext x y
  simp only [channelOf, ptrace2, Matrix.mul_apply, Matrix.conjTranspose_apply, krausIso,
    Fintype.sum_option, depolKraus, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  · rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, mul_one]
        calc _ = (((Real.sqrt (1 - q) : ℝ) : ℂ) * star ((Real.sqrt (1 - q) : ℝ) : ℂ)) * ρ x y := by ring
          _ = _ := by rw [h1q]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro j _ hj; simp [Ne.symm hj]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
            calc _ = (((Real.sqrt (q / d) : ℝ) : ℂ) * star ((Real.sqrt (q / d) : ℝ) : ℂ)) * ρ r r := by ring
              _ = _ := by rw [hqd]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hxy, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => by simp [Matrix.single_apply, hxy]
    · intro i _ hi
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero fun k _ => by simp [hi], zero_mul]
    · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma isIsometry_depolKraus (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    IsIsometry (krausIso (depolKraus q d)) := by
  have h1q : star (((Real.sqrt (1 - q) : ℝ) : ℂ)) * (((Real.sqrt (1 - q) : ℝ) : ℂ)) = ((1 - q : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hqd : star (((Real.sqrt (q / d) : ℝ) : ℂ)) * (((Real.sqrt (q / d) : ℝ) : ℂ)) = ((q / d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (div_nonneg hq0 (Nat.cast_nonneg d))
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausIso, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_option, depolKraus, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have hnone : ∑ b : Fin d, star (((Real.sqrt (1 - q) : ℝ) : ℂ) * (if b = x then 1 else 0)) *
      (((Real.sqrt (1 - q) : ℝ) : ℂ) * (if b = y then 1 else 0)) =
      if x = y then ((1 - q : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, mul_one]; exact h1q
      · simp [hxy]
    · intro b _ hb; simp [hb]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hsome : ∑ b : Fin d, ∑ i : Fin d, ∑ r : Fin d,
      star (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b x) *
        (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b y) =
      if x = y then (q : ℂ) else 0 := by
    have hinner : ∀ b : Fin d, ∑ i : Fin d, ∑ r : Fin d,
        star (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b x) *
          (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b y) =
        if x = y then ((q / d : ℝ) : ℂ) else 0 := fun b => by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]; exact hqd
          · simp [hxy]
        · intro r _ hr; simp [Matrix.single_apply, hr]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro i _ hi; exact Finset.sum_eq_zero fun r _ => by simp [hi]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hinner]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_natCast]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd0]
    · simp [hxy]
  rw [hnone, hsome]; by_cases hxy : x = y <;> simp [hxy]

private lemma isDensity_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    IsDensity (channelOf V ρ) := by
  constructor
  · let M : e → Matrix b a ℂ := fun ε b1 x => V (b1, ε) x
    have hsum : channelOf V ρ = ∑ ε : e, M ε * ρ * (M ε)ᴴ := by
      ext b1 b2; simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
    rw [hsum]; exact posSemidef_sum _ _ fun ε _ => hρ.1.mul_mul_conjTranspose_same _
  · have h1 : Matrix.trace (channelOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
      simp [channelOf, ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

private lemma isDensity_ensemble_avg {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix a a ℂ} (he : IsEnsemble p ρ) :
    IsDensity (∑ i, (p i : ℂ) • ρ i) := by
  refine ⟨posSemidef_sum _ _ fun i _ => (he.2.2 i).1.smul (a := (p i : ℂ)) (by exact_mod_cast he.1 i), ?_⟩
  rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, (he.2.2 _).2, smul_eq_mul, mul_one]; exact_mod_cast he.2.1

private lemma isIsometry_isoPi {k : ℕ} {a b e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Fin k → Matrix (b × e) a ℂ} (hV : ∀ i, IsIsometry (V i)) :
    IsIsometry (isoPi V) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.one_apply, Fintype.sum_prod_type]
  have hprod : ∑ p : Fin k → b, ∑ q : Fin k → e,
      star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
      ∏ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) := by
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.sum_prod_type']
    let e_pi : ((Fin k → b) × (Fin k → e)) ≃ (Fin k → b × e) :=
      ⟨fun pq i => (pq.1 i, pq.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
       fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [← Equiv.sum_comp e_pi.symm]
    simp only [e_pi, Equiv.coe_fn_symm_mk]
    rw [(Fintype.prod_sum fun i (p : b × e) => star (V i p (x i)) * V i p (y i)).symm]
    exact Finset.prod_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hprod]
  have hi : ∀ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) =
      if x i = y i then 1 else 0 := fun i => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
      using congr_fun (congr_fun (hV i) (x i)) (y i)
  simp_rw [hi]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private lemma depol_pow_one_submatrix {q : ℝ} {d : ℕ} (ω : Fin 1 → Unit)
    (ρ : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ) :
    let e : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
    (((depol q d).pow 1).out ω ρ).submatrix e e =
      channelOf (krausIso (depolKraus q d)) (ρ.submatrix e e) := by
  intro e
  ext x y
  change ∑ k : Fin 1 → Option (Fin d × Fin d),
      ((isoPi fun _ : Fin 1 => krausIso (depolKraus q d)) * ρ *
        (isoPi fun _ : Fin 1 => krausIso (depolKraus q d))ᴴ) (e x, k) (e y, k) =
    ∑ k : Option (Fin d × Fin d),
      (krausIso (depolKraus q d) * ρ.submatrix e e * (krausIso (depolKraus q d))ᴴ) (x, k) (y, k)
  let eE : Option (Fin d × Fin d) ≃ (Fin 1 → Option (Fin d × Fin d)) :=
    (Equiv.funUnique (Fin 1) (Option (Fin d × Fin d))).symm
  rw [← Equiv.sum_comp eE]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [isoPi, Fin.prod_univ_one, Matrix.submatrix_apply, e, eE, Equiv.funUnique_symm_apply]
    rfl
  · simp only [Matrix.conjTranspose_apply, isoPi, Fin.prod_univ_one, e, eE, Equiv.funUnique_symm_apply]
    rfl

/-! ## Section 2: Action of `id ⊗ 𝒟_q` on the canonical purification -/

private lemma depol_idTensor_purification {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) :
    let hH := hρ.1.isHermitian
    let lam := hH.eigenvalues
    let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (lam p.1) : ℂ) else 0
    entropy (idTensor (Fin d) (channelOf (krausIso (depolKraus q d))) (purification ρ)) =
      entropy (((1 - q : ℝ) : ℂ) • vecMulVec v (star v) +
        ((q / d : ℝ) : ℂ) • kron (Matrix.diagonal (fun m => (lam m : ℂ))) (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  intro hH lam v
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let Ubar : Matrix (Fin d) (Fin d) ℂ := U.map star
  have hUbar_mem : Ubar ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have h1 := congr_fun (congr_fun (unitary_mul_conjTranspose hH.eigenvectorUnitary.2) i) j
    have h2 := congr_arg star h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_sum, star_mul,
      star_star] at h2
    simp only [Ubar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.one_apply, star_star]
    have hsum : ∑ k : Fin d, star (U i k) * U j k = ∑ k : Fin d, U j k * star (U i k) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum]; convert h2 using 1
    by_cases hij : i = j <;> simp [hij]
  let W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := kron Ubar U
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose]
    change kroneckerMap (· * ·) Ubar U * kroneckerMap (· * ·) Ubarᴴ Uᴴ = 1
    rw [← Matrix.mul_kronecker_mul, unitary_mul_conjTranspose hUbar_mem,
      unitary_mul_conjTranspose hH.eigenvectorUnitary.2, Matrix.one_kronecker_one]
  -- S = cfc Real.sqrt ρ = U * diag(√lam) * Uᴴ
  have hS_eq : cfc Real.sqrt ρ = U * Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ)) * Uᴴ := by
    conv_lhs => rw [herm_spectral hH]
    exact cfc_conj_diag U hH.eigenvectorUnitary.2 lam Real.sqrt
  -- (W *ᵥ v) (i, k) = (cfc Real.sqrt ρ) k i
  have hWv : ∀ i k : Fin d, (W *ᵥ v) (i, k) = (cfc Real.sqrt ρ) k i := fun i k => by
    rw [hS_eq]
    simp only [Matrix.mulVec, dotProduct, W, kron, Matrix.kroneckerMap_apply, Ubar, Matrix.map_apply,
      Fintype.sum_prod_type, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]; ring
      · intro n _ hn; simp [hn]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro n _ hn; simp [Ne.symm hn]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  -- purification ρ = W * vecMulVec v (star v) * Wᴴ
  have hpur : purification ρ = W * vecMulVec v (star v) * Wᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [purification, vecMulVec_apply, Pi.star_apply, ← hWv]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply]
    have hL : (W *ᵥ v) (i, k) * star ((W *ᵥ v) (j, l)) =
        (∑ p, W (i, k) p * v p) * (∑ q', star (v q') * star (W (j, l) q')) := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  -- idTensor (Fin d) Φ (purification ρ) = W * M * Wᴴ
  have hidT : idTensor (Fin d) (channelOf (krausIso (depolKraus q d))) (purification ρ) =
      W * (((1 - q : ℝ) : ℂ) • vecMulVec v (star v) +
        ((q / d : ℝ) : ℂ) • kron (Matrix.diagonal (fun m => (lam m : ℂ))) (1 : Matrix (Fin d) (Fin d) ℂ)) * Wᴴ := by
    have hpt2 : ∀ i j : Fin d, ∑ k : Fin d, purification ρ (i, k) (j, k) =
        (Ubar * Matrix.diagonal (fun m => (lam m : ℂ)) * Ubarᴴ) i j := fun i j => by
      have hS2 : cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
        rw [hS_eq]
        conv_rhs => rw [herm_spectral hH]
        calc U * Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ)) *
                Matrix.diagonal (fun m => (Real.sqrt (lam m) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, unitary_conjTranspose_mul hH.eigenvectorUnitary.2, Matrix.one_mul]
          _ = U * Matrix.diagonal (fun m => (lam m : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext a b; by_cases hab : a = b
              · subst hab; simp only [Matrix.diagonal_apply_eq]; norm_cast; exact Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg a)
              · simp [hab]
      have hSH : (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ := by
        rw [hS_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        congr 2; ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab, Matrix.conjTranspose_apply]
      have hLHS : ∑ k : Fin d, purification ρ (i, k) (j, k) = ρ j i := by
        have h1 := congr_fun (congr_fun hS2 j) i; rw [Matrix.mul_apply] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [purification, vecMulVec_apply, Pi.star_apply]
        have hSk := congr_fun (congr_fun hSH j) k; rw [Matrix.conjTranspose_apply] at hSk
        rw [hSk, mul_comm]
      rw [hLHS]; conv_lhs => rw [herm_spectral hH]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Ubar, Matrix.map_apply, star_star]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
      · simp only [↓reduceIte]; ring
      · intro n _ hn; simp [hn]
      · intro hm; exact absurd (Finset.mem_univ m) hm
      · intro n _ hn; simp [hn]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hterm2 : kron (Ubar * Matrix.diagonal (fun m => (lam m : ℂ)) * Ubarᴴ) (1 : Matrix (Fin d) (Fin d) ℂ) =
        W * kron (Matrix.diagonal (fun m => (lam m : ℂ))) (1 : Matrix (Fin d) (Fin d) ℂ) * Wᴴ := by
      simp only [W, kron_conjTranspose]
      change kroneckerMap (· * ·) _ 1 =
        kroneckerMap (· * ·) Ubar U * kroneckerMap (· * ·) _ 1 * kroneckerMap (· * ·) Ubarᴴ Uᴴ
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        unitary_mul_conjTranspose hH.eigenvectorUnitary.2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← hpur, ← hterm2]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [idTensor]
    let Mij : Matrix (Fin d) (Fin d) ℂ := fun r s => purification ρ (i, r) (j, s)
    have hdep := congr_fun (congr_fun (depol_out_eq q hq0 hq1 Mij) k) l
    change channelOf (krausIso (depolKraus q d)) Mij k l = _
    rw [hdep]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      kron, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag]
    change ((1 - q : ℝ) : ℂ) * purification ρ (i, k) (j, l) +
      ((q / d : ℝ) : ℂ) * (∑ r : Fin d, purification ρ (i, r) (j, r)) * (if k = l then 1 else 0) = _
    rw [hpt2 i j]; ring
  rw [hidT]
  exact entropy_conj_unitary ⟨W, hW_mem⟩ _

/-! ## Section 3: Boundary cases `q = 0` and `q = 1` -/

private lemma depol_gap_zero {d : ℕ} (hd : 1 ≤ d) :
    QE (channelOf (krausIso (depolKraus 0 d))) - (depol 0 d).capC = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hΦ : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, channelOf (krausIso (depolKraus 0 d)) ρ = ρ := fun ρ => by
    rw [depol_out_eq 0 le_rfl zero_le_one]; simp
  -- 1. QE = log₂ d
  have hQE : QE (channelOf (krausIso (depolKraus 0 d))) = Real.logb 2 d := by
    have hmut_eq : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ →
        mutualInfoChannel (channelOf (krausIso (depolKraus 0 d))) ρ / 2 = entropy ρ := fun ρ hρ => by
      unfold mutualInfoChannel
      rw [hΦ ρ, depol_idTensor_purification le_rfl zero_le_one hρ]
      simp only [sub_zero, zero_div, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
      have hH := hρ.1.isHermitian
      let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (hH.eigenvalues p.1) : ℂ) else 0
      have hv_norm : ∑ p : Fin d × Fin d, ‖v p‖ ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ i : Fin d, ∑ j : Fin d, ‖v (i, j)‖ ^ 2 = hH.eigenvalues i := fun i => by
          rw [Finset.sum_eq_single i]
          · simp [v, Complex.norm_real, Real.sq_sqrt (hρ.1.eigenvalues_nonneg i)]
          · intro j _ hj; simp [v, Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [h1]
        have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
        rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
      have hent0 : entropy (vecMulVec v (star v)) = 0 := by
        have h := entropy_rankOne_add_scalar v hv_norm zero_le_one le_rfl
        simpa using h
      rw [hent0]; ring
    unfold QE
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, isDensity_max_mixed hd, rfl⟩ ?_
      rintro w ⟨ρ, hρ, rfl⟩
      rw [hmut_eq ρ hρ]
      simpa using (entropy_bounds_of_density hρ).2
    · have hbdd : BddAbove {w | ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ ∧
          w = mutualInfoChannel (channelOf (krausIso (depolKraus 0 d))) ρ / 2} := by
        refine ⟨Real.logb 2 d, ?_⟩
        rintro w ⟨ρ, hρ, rfl⟩; rw [hmut_eq ρ hρ]; simpa using (entropy_bounds_of_density hρ).2
      have hval := hmut_eq _ (isDensity_max_mixed hd)
      rw [entropy_max_mixed hd] at hval
      exact hval ▸ le_csSup hbdd ⟨_, isDensity_max_mixed hd, rfl⟩
  -- 2. capC = log₂ d
  have hcapC : (depol 0 d).capC = Real.logb 2 d := by
    have hholevo_eq : ∀ (n : ℕ) {m : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        ((depol 0 d).pow n).holevo p ρ = holevoOp (((depol 0 d).pow n).out (fun _ => ())) p ρ := by
      intro n m p ρ; unfold LChannel.holevo
      have hconst : (fun ω : ((depol 0 d).pow n).Ω => holevoOp (((depol 0 d).pow n).out ω) p ρ) =
          fun _ => holevoOp (((depol 0 d).pow n).out (fun _ => ())) p ρ :=
        funext fun ω => by congr 1
      rw [hconst, integral_const]; simp [Measure.real]
    have hchi_le : ∀ n : ℕ, 1 ≤ n → ((depol 0 d).pow n).chi ≤ (n : ℝ) * Real.logb 2 d := by
      intro n hn
      unfold LChannel.chi
      let x0 : Fin n → Fin d := fun _ => ⟨0, by omega⟩
      let ρ0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := vecMulVec (Pi.single x0 (1 : ℂ)) (star (Pi.single x0 (1 : ℂ)))
      have hρ0 : IsDensity ρ0 := by
        refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
        simp only [ρ0, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_eq_single x0]; · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ x0) hx
      refine csSup_le ⟨_, 1, fun _ => 1, fun _ => ρ0, ⟨fun _ => zero_le_one, by simp, fun _ => hρ0⟩, rfl⟩ ?_
      rintro v ⟨m, p, ρ, he, rfl⟩
      rw [hholevo_eq n p ρ]; unfold holevoOp
      have hiso : IsIsometry (((depol 0 d).pow n).iso (fun _ => ())) :=
        isIsometry_isoPi fun _ => isIsometry_depolKraus 0 le_rfl zero_le_one hd
      have hup : entropy (((depol 0 d).pow n).out (fun _ => ()) (∑ i, (p i : ℂ) • ρ i)) ≤ (n : ℝ) * Real.logb 2 d := by
        have hb := (entropy_bounds_of_density (isDensity_channelOf _ hiso (isDensity_ensemble_avg he))).2
        have hcard : (Fintype.card (Fin n → Fin d) : ℝ) = (d : ℝ) ^ n := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [hcard, Real.logb_pow] at hb
        exact hb
      have hnn : 0 ≤ ∑ i, p i * entropy (((depol 0 d).pow n).out (fun _ => ()) (ρ i)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (he.1 i)
          (entropy_bounds_of_density (isDensity_channelOf _ hiso (he.2.2 i))).1
      linarith
    refine le_antisymm ?_ ?_
    · unfold LChannel.capC
      refine csSup_le ⟨_, 1, le_refl 1, rfl⟩ ?_
      rintro v ⟨n, hn, rfl⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1 := div_le_div_of_nonneg_right (hchi_le n hn) hn_pos.le
      rwa [mul_div_cancel_left₀ _ hn_pos.ne'] at h1
    · have hbddC : BddAbove {v | ∃ n : ℕ, 1 ≤ n ∧ v = ((depol 0 d).pow n).chi / n} := by
        refine ⟨Real.logb 2 d, ?_⟩
        rintro v ⟨n, hn, rfl⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 := div_le_div_of_nonneg_right (hchi_le n hn) hn_pos.le
        rwa [mul_div_cancel_left₀ _ hn_pos.ne'] at h1
      have h1_le : ((depol 0 d).pow 1).chi ≤ (depol 0 d).capC := by
        unfold LChannel.capC
        simpa using le_csSup hbddC ⟨1, le_refl 1, rfl⟩
      have hbdd1 : BddAbove {v | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ),
          IsEnsemble p ρ ∧ v = ((depol 0 d).pow 1).holevo p ρ} := by
        refine ⟨Real.logb 2 d, ?_⟩
        rintro v ⟨m, p, ρ, he, rfl⟩
        rw [hholevo_eq 1 p ρ]; unfold holevoOp
        have hiso : IsIsometry (((depol 0 d).pow 1).iso (fun _ => ())) :=
          isIsometry_isoPi fun _ => isIsometry_depolKraus 0 le_rfl zero_le_one hd
        have hup : entropy (((depol 0 d).pow 1).out (fun _ => ()) (∑ i, (p i : ℂ) • ρ i)) ≤ Real.logb 2 d := by
          have hb := (entropy_bounds_of_density (isDensity_channelOf _ hiso (isDensity_ensemble_avg he))).2
          have hcard : (Fintype.card (Fin 1 → Fin d) : ℝ) = (d : ℝ) := by simp
          rw [hcard] at hb; exact hb
        have hnn : 0 ≤ ∑ i, p i * entropy (((depol 0 d).pow 1).out (fun _ => ()) (ρ i)) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (he.1 i)
            (entropy_bounds_of_density (isDensity_channelOf _ hiso (he.2.2 i))).1
        linarith
      let e : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
      let p : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
      let ρ : Fin d → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ :=
        fun k => vecMulVec (Pi.single (e k) (1 : ℂ)) (star (Pi.single (e k) (1 : ℂ)))
      have he : IsEnsemble p ρ := by
        refine ⟨fun _ => inv_nonneg.mpr hd_pos.le, by simp [p, hd_pos.ne'], fun k => ?_⟩
        refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
        simp only [ρ, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_eq_single (e k)]; · simp
        · intro y _ hy; simp [hy]
        · intro hk; exact absurd (Finset.mem_univ (e k)) hk
      have hholevo_val : ((depol 0 d).pow 1).holevo p ρ = Real.logb 2 d := by
        rw [hholevo_eq 1 p ρ]; unfold holevoOp
        have havg_sub : (∑ k : Fin d, (p k : ℂ) • ρ k).submatrix e e =
            (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext x y; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
            ρ, p, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy, Ne.symm hxy]
          · intro k _ hk; simp [Pi.single_apply, Ne.symm hk]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        have hH_avg : entropy (((depol 0 d).pow 1).out (fun _ => ()) (∑ k : Fin d, (p k : ℂ) • ρ k)) = Real.logb 2 d := by
          rw [← entropy_submatrix e, depol_pow_one_submatrix, havg_sub, hΦ, entropy_max_mixed hd]
        have hH_each : ∀ k : Fin d, entropy (((depol 0 d).pow 1).out (fun _ => ()) (ρ k)) = 0 := fun k => by
          have hsubk : (ρ k).submatrix e e = vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
            ext x y; simp [ρ, vecMulVec_apply, Pi.single_apply]
          rw [← entropy_submatrix e, depol_pow_one_submatrix, hsubk, hΦ]
          have hnorm : ∑ x : Fin d, ‖(Pi.single k (1 : ℂ) : Fin d → ℂ) x‖ ^ 2 = 1 := by
            rw [Finset.sum_eq_single k]; · simp
            · intro x _ hx; simp [hx]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          simpa using entropy_rankOne_add_scalar _ hnorm zero_le_one le_rfl
        rw [hH_avg]; simp [hH_each]
      have hval_le : Real.logb 2 d ≤ ((depol 0 d).pow 1).chi := by
        unfold LChannel.chi
        exact hholevo_val ▸ le_csSup hbdd1 ⟨d, p, ρ, he, rfl⟩
      exact hval_le.trans h1_le
  rw [hQE, hcapC, sub_self]

private lemma depol_gap_one {d : ℕ} (hd : 1 ≤ d) :
    QE (channelOf (krausIso (depolKraus 1 d))) - (depol 1 d).capC = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- 1. QE = 0
  have hQE : QE (channelOf (krausIso (depolKraus 1 d))) = 0 := by
    have hmut0 : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ →
        mutualInfoChannel (channelOf (krausIso (depolKraus 1 d))) ρ / 2 = 0 := fun ρ hρ => by
      unfold mutualInfoChannel
      have hΦρ : channelOf (krausIso (depolKraus 1 d)) ρ =
          (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [depol_out_eq 1 zero_le_one le_rfl ρ, hρ.2]; simp
      rw [hΦρ, entropy_max_mixed hd, depol_idTensor_purification zero_le_one le_rfl hρ]
      simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add, one_div]
      have hH := hρ.1.isHermitian
      have hdiag : (((d : ℝ)⁻¹ : ℝ) : ℂ) • kron (Matrix.diagonal fun m => (hH.eigenvalues m : ℂ))
            (1 : Matrix (Fin d) (Fin d) ℂ) =
          Matrix.diagonal (fun p : Fin d × Fin d => (((d : ℝ)⁻¹ * hH.eigenvalues p.1 : ℝ) : ℂ)) := by
        ext ⟨i, k⟩ ⟨j, l⟩
        by_cases hi : i = j <;> by_cases hk : k = l <;>
          simp [hi, hk, kron, Matrix.kroneckerMap_apply]
      rw [hdiag, entropy_diagonal_real, entropy_hermitian_eq_shannon hH]
      unfold shannon
      have hsum_eig : ∑ i : Fin d, hH.eigenvalues i = 1 := by
        have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
        rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
      have hprod_sum : ∑ p : Fin d × Fin d, Real.negMulLog ((d : ℝ)⁻¹ * hH.eigenvalues p.1) =
          (∑ i : Fin d, Real.negMulLog (hH.eigenvalues i)) + Real.log d := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ i : Fin d, ∑ _k : Fin d, Real.negMulLog ((d : ℝ)⁻¹ * hH.eigenvalues i) =
            Real.negMulLog (hH.eigenvalues i) + hH.eigenvalues i * Real.log d := fun i => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            negMulLog_mul_nonneg (inv_nonneg.mpr hd_pos.le) (hρ.1.eigenvalues_nonneg i)]
          have h1 : (d : ℝ) * ((d : ℝ)⁻¹ * Real.negMulLog (hH.eigenvalues i)) = Real.negMulLog (hH.eigenvalues i) := by
            field_simp [hd_pos.ne']
          have h2 : (d : ℝ) * (Real.negMulLog (d : ℝ)⁻¹ * hH.eigenvalues i) = hH.eigenvalues i * Real.log d := by
            simp only [Real.negMulLog, Real.log_inv]; field_simp [hd_pos.ne']
          linarith
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_eig, one_mul]
      rw [hprod_sum, Real.logb]; field_simp [hlog2.ne']; ring
    unfold QE
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, isDensity_max_mixed hd, rfl⟩ ?_
      rintro w ⟨ρ, hρ, rfl⟩; rw [hmut0 ρ hρ]
    · have hbdd : BddAbove {w | ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ ∧
          w = mutualInfoChannel (channelOf (krausIso (depolKraus 1 d))) ρ / 2} := by
        refine ⟨0, ?_⟩; rintro w ⟨ρ, hρ, rfl⟩; rw [hmut0 ρ hρ]
      exact (hmut0 _ (isDensity_max_mixed hd)) ▸ le_csSup hbdd ⟨_, isDensity_max_mixed hd, rfl⟩
  -- 2. capC = 0 (since (depol 1 d).pow n outputs the constant state I / d^n on all densities)
  have hcapC : (depol 1 d).capC = 0 := by
    have hout_const : ∀ (n : ℕ) (ω : Fin n → Unit) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        IsDensity ρ → ((depol 1 d).pow n).out ω ρ =
          (((d : ℝ) ^ n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
      intro n ω ρ hρ
      have hqd : (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) * star (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) = (d : ℂ)⁻¹ := by
        simp only [Complex.star_def, Complex.conj_ofReal, one_div]
        norm_cast; rw [Real.mul_self_sqrt (inv_nonneg.mpr hd_pos.le)]; push_cast; rfl
      ext x y
      change ∑ ε : Fin n → Option (Fin d × Fin d),
          ((isoPi fun _ : Fin n => krausIso (depolKraus 1 d)) * ρ *
            (isoPi fun _ : Fin n => krausIso (depolKraus 1 d))ᴴ) (x, ε) (y, ε) =
        (((d : ℝ) ^ n : ℝ)⁻¹ : ℂ) * if x = y then 1 else 0
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, krausIso]
      -- Only ε with every ε i = some (r i, s i) survives; none gives √(1 - 1) = 0
      have hterm : ∀ ε : Fin n → Option (Fin d × Fin d),
          (∑ b : Fin n → Fin d, (∑ a : Fin n → Fin d, (∏ i, depolKraus 1 d (ε i) (x i) (a i)) * ρ a b) *
            star (∏ i, depolKraus 1 d (ε i) (y i) (b i))) =
          if h : ∀ i, (ε i).isSome then
            let r : Fin n → Fin d := fun i => ((ε i).get (h i)).1
            let s : Fin n → Fin d := fun i => ((ε i).get (h i)).2
            if r = x ∧ r = y then ((d : ℂ)⁻¹ ^ n) * ρ s s else 0
          else 0 := fun ε => by
        by_cases hall : ∀ i, (ε i).isSome
        · rw [dif_pos hall]
          let r : Fin n → Fin d := fun i => ((ε i).get (hall i)).1
          let s : Fin n → Fin d := fun i => ((ε i).get (hall i)).2
          have hε : ∀ i, ε i = some (r i, s i) := fun i => by simp [r, s]
          have hK : ∀ (u v : Fin n → Fin d),
              ∏ i, depolKraus 1 d (ε i) (u i) (v i) =
              if r = u ∧ s = v then (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) ^ n else 0 := fun u v => by
            simp_rw [hε, depolKraus, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
            by_cases hru : r = u ∧ s = v
            · rcases hru with ⟨rfl, rfl⟩; simp [Finset.prod_const]
            · simp only [hru, ↓reduceIte]
              have hex : ∃ i, ¬ (r i = u i ∧ s i = v i) := by
                by_contra h; push Not at h
                exact hru ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
              obtain ⟨i0, hi0⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
          simp_rw [hK]
          by_cases hxy : r = x ∧ r = y
          · rw [if_pos hxy]
            rcases hxy with ⟨hrx, hry⟩
            have hxy' : x = y := hrx.symm.trans hry
            subst hxy'
            rw [Finset.sum_eq_single s]
            · rw [Finset.sum_eq_single s]
              · simp only [hrx, and_self, ↓reduceIte, star_pow]
                calc (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) ^ n * ρ s s *
                      star (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) ^ n
                    = ((((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) * star (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ))) ^ n * ρ s s := by
                      rw [mul_pow]; ring
                  _ = (d : ℂ)⁻¹ ^ n * ρ s s := by rw [hqd]
              · intro a _ ha; simp [Ne.symm ha]
              · intro hs; exact absurd (Finset.mem_univ s) hs
            · intro b _ hb; simp [Ne.symm hb]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          · rw [if_neg hxy]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hry : r = y
            · have hrx : r ≠ x := fun h => hxy ⟨h, hry⟩
              rw [Finset.sum_eq_zero fun a _ => by simp [hrx], zero_mul]
            · simp [hry]
        · rw [dif_neg hall]
          push Not at hall; obtain ⟨i0, hi0⟩ := hall
          have hnone : ε i0 = none := Option.not_isSome_iff_eq_none.mp hi0
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 : ∏ i, depolKraus 1 d (ε i) (y i) (b i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hnone, depolKraus])
          rw [h0, star_zero, mul_zero]
      simp_rw [hterm]
      -- Sum over ε with all isSome via bijection with (r, s)
      let f_some : (Fin n → Fin d) × (Fin n → Fin d) → (Fin n → Option (Fin d × Fin d)) :=
        fun rs i => some (rs.1 i, rs.2 i)
      have hf_inj : Function.Injective f_some := fun ⟨r1, s1⟩ ⟨r2, s2⟩ h => by
        have h1 : ∀ i, (r1 i, s1 i) = (r2 i, s2 i) := fun i => Option.some.inj (congr_fun h i)
        exact Prod.ext (funext fun i => congr_arg Prod.fst (h1 i)) (funext fun i => congr_arg Prod.snd (h1 i))
      have hsum_eq : ∑ ε : Fin n → Option (Fin d × Fin d),
            (if h : ∀ i, (ε i).isSome then
              if (fun i => ((ε i).get (h i)).1) = x ∧ (fun i => ((ε i).get (h i)).1) = y then
                (d : ℂ)⁻¹ ^ n * ρ (fun i => ((ε i).get (h i)).2) (fun i => ((ε i).get (h i)).2)
              else 0
            else 0) =
          ∑ rs : (Fin n → Fin d) × (Fin n → Fin d),
            if rs.1 = x ∧ rs.1 = y then (d : ℂ)⁻¹ ^ n * ρ rs.2 rs.2 else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ε : Fin n → Option (Fin d × Fin d) => ∀ i, (ε i).isSome)]
        have hzero_rest : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Option (Fin d × Fin d) => ¬ ∀ i, (ε i).isSome),
            (if h : ∀ i, (ε i).isSome then
              if (fun i => ((ε i).get (h i)).1) = x ∧ (fun i => ((ε i).get (h i)).1) = y then
                (d : ℂ)⁻¹ ^ n * ρ (fun i => ((ε i).get (h i)).2) (fun i => ((ε i).get (h i)).2)
              else 0
            else 0) = 0 :=
          Finset.sum_eq_zero fun ε hε => dif_neg (Finset.mem_filter.mp hε).2
        rw [hzero_rest, add_zero]
        symm
        refine Finset.sum_bij (fun rs _ => f_some rs)
          (fun rs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [f_some]⟩)
          (fun _ _ _ _ h => hf_inj h)
          (fun ε hε => ⟨⟨fun i => ((ε i).get ((Finset.mem_filter.mp hε).2 i)).1,
            fun i => ((ε i).get ((Finset.mem_filter.mp hε).2 i)).2⟩,
            Finset.mem_univ _, funext fun i => by simp [f_some]⟩)
          (fun ⟨r, s⟩ _ => by simp [f_some])
      rw [hsum_eq, Fintype.sum_prod_type]
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, mul_one, and_self]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          have htr : ∑ s : Fin n → Fin d, ρ s s = 1 := hρ.2
          rw [htr, mul_one, inv_pow]; push_cast; rfl
        · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · simp only [hxy, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
          by_cases hrx : r = x
          · subst hrx; simp [hxy]
          · simp [hrx]
    have hholevo0 : ∀ (n : ℕ) {m : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        IsEnsemble p ρ → ((depol 1 d).pow n).holevo p ρ = 0 := by
      intro n m p ρ he
      unfold LChannel.holevo
      have h0 : ∀ ω : ((depol 1 d).pow n).Ω, holevoOp (((depol 1 d).pow n).out ω) p ρ = 0 := fun ω => by
        unfold holevoOp
        rw [hout_const n ω _ (isDensity_ensemble_avg he)]
        simp_rw [fun i => hout_const n ω (ρ i) (he.2.2 i), ← Finset.sum_mul, he.2.1, one_mul, sub_self]
      simp [h0]
    have hchi0 : ∀ n : ℕ, ((depol 1 d).pow n).chi = 0 := fun n => by
      unfold LChannel.chi
      let x0 : Fin n → Fin d := fun _ => ⟨0, by omega⟩
      let ρ0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := vecMulVec (Pi.single x0 (1 : ℂ)) (star (Pi.single x0 (1 : ℂ)))
      have hρ0 : IsDensity ρ0 := by
        refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
        simp only [ρ0, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_eq_single x0]; · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ x0) hx
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, 1, fun _ => 1, fun _ => ρ0, ⟨fun _ => zero_le_one, by simp, fun _ => hρ0⟩, rfl⟩ ?_
        rintro v ⟨m, p, ρ, he, rfl⟩; rw [hholevo0 n p ρ he]
      · have hbdd : BddAbove {v | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
            IsEnsemble p ρ ∧ v = ((depol 1 d).pow n).holevo p ρ} := by
          refine ⟨0, ?_⟩; rintro v ⟨m, p, ρ, he, rfl⟩; rw [hholevo0 n p ρ he]
        exact (hholevo0 n (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ρ0) ⟨fun _ => zero_le_one, by simp, fun _ => hρ0⟩) ▸
          le_csSup hbdd ⟨1, fun _ => 1, fun _ => ρ0, ⟨fun _ => zero_le_one, by simp, fun _ => hρ0⟩, rfl⟩
    unfold LChannel.capC
    have hset : {v | ∃ n : ℕ, 1 ≤ n ∧ v = ((depol 1 d).pow n).chi / n} = {0} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩; rw [hchi0 n, zero_div]
      · rintro rfl; exact ⟨1, le_refl 1, by rw [hchi0 1, zero_div]⟩
    rw [hset, csSup_singleton]
  rw [hQE, hcapC, sub_self]

/-! ## Section 4: Sharp bounds on `QE (𝒟_q)` for `0 < q < 1`, `2 ≤ d` -/

private lemma depol_QE_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d) :
    Real.logb 2 d -
      (Real.negMulLog (1 - q + q / (d : ℝ) ^ 2) + ((d ^ 2 - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ) ^ 2)) /
        (2 * Real.log 2) ≤
      QE (channelOf (krausIso (depolKraus q d))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Φ := channelOf (krausIso (depolKraus q d))
  have hbdd : BddAbove {v | ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ ∧ v = mutualInfoChannel Φ ρ / 2} := by
    refine ⟨Real.logb 2 d, ?_⟩
    rintro v ⟨ρ, hρ, rfl⟩
    unfold mutualInfoChannel
    have h1 := (entropy_bounds_of_density hρ).2
    have h2 := (entropy_bounds_of_density (isDensity_channelOf _ (isIsometry_depolKraus q hq0.le hq1.le (by omega)) hρ)).2
    have h3 : 0 ≤ entropy (idTensor (Fin d) Φ (purification ρ)) := by
      rw [depol_idTensor_purification hq0.le hq1.le hρ]
      have hH := hρ.1.isHermitian
      let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (hH.eigenvalues p.1) : ℂ) else 0
      have hM_dens : IsDensity (((1 - q : ℝ) : ℂ) • vecMulVec v (star v) +
          ((q / d : ℝ) : ℂ) • kron (Matrix.diagonal fun m => (hH.eigenvalues m : ℂ)) (1 : Matrix (Fin d) (Fin d) ℂ)) := by
        have hsum_eig : ∑ m : Fin d, (hH.eigenvalues m : ℂ) = 1 := by
          simpa [hρ.2] using hH.trace_eq_sum_eigenvalues.symm
        refine ⟨((Matrix.posSemidef_vecMulVec_self_star v).smul (a := ((1 - q : ℝ) : ℂ)) (by exact_mod_cast (by linarith : 0 ≤ 1 - q))).add
          (((Matrix.posSemidef_diagonal_iff.mpr fun m => by exact_mod_cast hρ.1.eigenvalues_nonneg m).kronecker
            (Matrix.PosSemidef.one (n := Fin d) (R := ℂ))).smul (a := ((q / d : ℝ) : ℂ))
            (by exact_mod_cast div_nonneg hq0.le hd_pos.le)), ?_⟩
        have hv_tr : Matrix.trace (vecMulVec v (star v)) = 1 := by
          simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, v]
          have h1 : ∀ i : Fin d, ∑ j : Fin d, (if i = j then (Real.sqrt (hH.eigenvalues i) : ℂ) else 0) *
              star (if i = j then (Real.sqrt (hH.eigenvalues i) : ℂ) else 0) = (hH.eigenvalues i : ℂ) := fun i => by
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              norm_cast; exact Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg i)
            · intro j _ hj; simp [Ne.symm hj]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          simp_rw [h1]; exact hsum_eig
        have hk_tr : Matrix.trace (kron (Matrix.diagonal fun m => (hH.eigenvalues m : ℂ)) (1 : Matrix (Fin d) (Fin d) ℂ)) = (d : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, kron, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
            Matrix.one_apply, ↓reduceIte, mul_one, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_eig, mul_one]
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hv_tr, hk_tr, smul_eq_mul, smul_eq_mul]
        push_cast; field_simp [hd0]; ring
      exact (entropy_bounds_of_density hM_dens).1
    simp only [Fintype.card_fin] at h1 h2
    linarith
  let ρ0 : Matrix (Fin d) (Fin d) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hρ0 : IsDensity ρ0 := isDensity_max_mixed (by omega)
  have hΦρ0 : Φ ρ0 = ρ0 := by
    dsimp only [Φ]
    rw [depol_out_eq q hq0.le hq1.le ρ0, hρ0.2, mul_one]
    ext i j; by_cases h : i = j
    · subst h; simp only [ρ0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
      push_cast; field_simp [hd0]; ring
    · simp [ρ0, h]
  have hH0 : entropy ρ0 = Real.logb 2 d := entropy_max_mixed (by omega)
  have hpur0 : entropy (idTensor (Fin d) Φ (purification ρ0)) =
      (Real.negMulLog (1 - q + q / (d : ℝ) ^ 2) + ((d ^ 2 - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ) ^ 2)) / Real.log 2 := by
    rw [depol_idTensor_purification hq0.le hq1.le hρ0]
    have hH := hρ0.1.isHermitian
    have heig : ∀ m : Fin d, hH.eigenvalues m = (d : ℝ)⁻¹ := fun m => by
      have hev : ρ0 *ᵥ (hH.eigenvectorBasis m).ofLp = (hH.eigenvalues m : ℂ) • (hH.eigenvectorBasis m).ofLp := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis m
      have h1 : ρ0 *ᵥ (hH.eigenvectorBasis m).ofLp = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (hH.eigenvectorBasis m).ofLp := by
        change ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (hH.eigenvectorBasis m).ofLp = _
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hne : (hH.eigenvectorBasis m).ofLp ≠ 0 := fun hz => by
        have hn := hH.eigenvectorBasis.orthonormal.1 m
        have : hH.eigenvectorBasis m = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      have hsub : ((hH.eigenvalues m : ℂ) - (((d : ℝ)⁻¹ : ℝ) : ℂ)) • (hH.eigenvectorBasis m).ofLp = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hev.symm.trans h1
      exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
    let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (hH.eigenvalues p.1) : ℂ) else 0
    have hv_norm : ∑ p : Fin d × Fin d, ‖v p‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin d, ∑ j : Fin d, ‖v (i, j)‖ ^ 2 = (d : ℝ)⁻¹ := fun i => by
        rw [Finset.sum_eq_single i]
        · simp [v, heig i, Complex.norm_real]
        · intro j _ hj; simp [v, Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hd_pos.ne'
    have hkron_eq : ((q / d : ℝ) : ℂ) • kron (Matrix.diagonal fun m => (hH.eigenvalues m : ℂ)) (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((q / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      by_cases hi : i = j <;> by_cases hk : k = l
      · subst hi; subst hk
        simp only [Matrix.smul_apply, kron, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
          ↓reduceIte, mul_one, smul_eq_mul, heig i]
        push_cast; field_simp [hd0]
      · simp [hi, hk, kron, Matrix.kroneckerMap_apply]
      · simp [hi, hk, kron, Matrix.kroneckerMap_apply]
      · simp [hi, hk, kron, Matrix.kroneckerMap_apply]
    rw [hkron_eq, entropy_rankOne_add_scalar v hv_norm (by linarith) (by positivity)]
    have hcard : Fintype.card (Fin d × Fin d) = d ^ 2 := by simp [sq]
    rw [hcard]
  have hval : mutualInfoChannel Φ ρ0 / 2 =
      Real.logb 2 d -
        (Real.negMulLog (1 - q + q / (d : ℝ) ^ 2) + ((d ^ 2 - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ) ^ 2)) /
          (2 * Real.log 2) := by
    unfold mutualInfoChannel; rw [hΦρ0, hH0, hpur0]; ring
  exact hval ▸ le_csSup hbdd ⟨ρ0, hρ0, rfl⟩

private lemma depol_QE_upper {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d) :
    QE (channelOf (krausIso (depolKraus q d))) ≤
      ((2 - q + q / (d : ℝ)) * Real.logb 2 d -
        ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ)) / Real.log 2 -
        min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) / Real.log 2) / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Φ := channelOf (krausIso (depolKraus q d))
  unfold QE
  refine csSup_le ⟨_, _, isDensity_max_mixed (by omega), rfl⟩ ?_
  rintro val ⟨ρ, hρ, rfl⟩
  unfold mutualInfoChannel
  have hH := hρ.1.isHermitian
  let lam := hH.eigenvalues
  have hlam0 : ∀ i, 0 ≤ lam i := hρ.1.eigenvalues_nonneg
  have hlam1 : ∑ i : Fin d, lam i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
  -- Rewrite entropy of (id ⊗ Φ)(purification ρ) via block-diagonal split
  let v : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (lam p.1) : ℂ) else 0
  let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    ((1 - q : ℝ) : ℂ) • vecMulVec v (star v) +
      ((q / d : ℝ) : ℂ) • kron (Matrix.diagonal (fun m => (lam m : ℂ))) (1 : Matrix (Fin d) (Fin d) ℂ)
  have hM_ent : entropy (idTensor (Fin d) Φ (purification ρ)) = entropy M :=
    depol_idTensor_purification hq0.le hq1.le hρ
  let w : Fin d → ℂ := fun i => (Real.sqrt (lam i) : ℂ)
  let A : Matrix (Fin d) (Fin d) ℂ :=
    ((1 - q : ℝ) : ℂ) • vecMulVec w (star w) + ((q / d : ℝ) : ℂ) • Matrix.diagonal (fun i => (lam i : ℂ))
  let Off := {p : Fin d × Fin d // p.1 ≠ p.2}
  let B : Matrix Off Off ℂ := Matrix.diagonal (fun p => (((q / d) * lam p.1.1 : ℝ) : ℂ))
  let e : (Fin d ⊕ Off) ≃ (Fin d × Fin d) :=
    { toFun := Sum.elim (fun i => (i, i)) Subtype.val
      invFun := fun p => if h : p.1 = p.2 then Sum.inl p.1 else Sum.inr ⟨p, h⟩
      left_inv := fun x => by cases x with | inl i => simp | inr p => simp [p.2]
      right_inv := fun ⟨i, j⟩ => by by_cases h : i = j <;> simp [h] }
  have hM_blk : M.submatrix e e = Matrix.fromBlocks A 0 0 B := by
    ext (i | ⟨⟨i1, i2⟩, hi⟩) (j | ⟨⟨j1, j2⟩, hj⟩)
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
        M, A, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v, w,
        kron, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
        M, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v, kron, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
      have hj' : j1 ≠ j2 := hj
      by_cases h1 : i = j1
      · subst h1; simp [hj']
      · simp [h1, hj']
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
        M, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v, kron, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
      have hi' : i1 ≠ i2 := hi
      by_cases h1 : i1 = j
      · subst h1; simp [hi', Ne.symm hi']
      · simp [h1, hi']
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        M, B, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v, hi, hj, ↓reduceIte,
        zero_mul, mul_zero, zero_add, kron, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2
      · subst h1; subst h2; simp
      · subst h1
        have hne : (⟨(i1, i2), hi⟩ : Off) ≠ ⟨(i1, j2), hj⟩ := fun h => h2 (congr_arg (fun z => z.1.2) h)
        simp [h2, hne]
      · subst h2
        have hne : (⟨(i1, i2), hi⟩ : Off) ≠ ⟨(j1, i2), hj⟩ := fun h => h1 (congr_arg (fun z => z.1.1) h)
        simp [h1, hne]
      · have hne : (⟨(i1, i2), hi⟩ : Off) ≠ ⟨(j1, j2), hj⟩ := fun h => h1 (congr_arg (fun z => z.1.1) h)
        simp [h1, h2, hne]
  have hA_psd : A.PosSemidef :=
    ((Matrix.posSemidef_vecMulVec_self_star w).smul (a := ((1 - q : ℝ) : ℂ)) (by exact_mod_cast (by linarith : 0 ≤ 1 - q))).add
      ((Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hlam0 i).smul (a := ((q / d : ℝ) : ℂ))
        (by exact_mod_cast div_nonneg hq0.le hd_pos.le))
  have hB_herm : B.IsHermitian := (Matrix.posSemidef_diagonal_iff.mpr fun p => by
    exact_mod_cast mul_nonneg (div_nonneg hq0.le hd_pos.le) (hlam0 p.1.1)).isHermitian
  have hM_split : entropy M = entropy A + entropy B := by
    rw [← entropy_submatrix e, hM_blk, entropy_sum_blockDiag hA_psd.isHermitian hB_herm]
  -- Exact value of entropy B
  have hEntB : entropy B = (((d - 1 : ℕ) : ℝ) * (q / (d : ℝ))) * entropy ρ +
      (((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ))) / Real.log 2 := by
    rw [entropy_diagonal_real, entropy_hermitian_eq_shannon hH]
    unfold shannon
    have hsumB : ∑ p : Off, Real.negMulLog ((q / (d : ℝ)) * lam p.1.1) =
        ((d - 1 : ℕ) : ℝ) * ∑ i : Fin d, Real.negMulLog ((q / (d : ℝ)) * lam i) := by
      have h1 : ∑ p : Off, Real.negMulLog ((q / (d : ℝ)) * lam p.1.1) =
          ∑ i : Fin d, ∑ j : Fin d, if i ≠ j then Real.negMulLog ((q / (d : ℝ)) * lam i) else 0 := by
        rw [← Fintype.sum_prod_type (fun p : Fin d × Fin d => if p.1 ≠ p.2 then Real.negMulLog ((q / (d : ℝ)) * lam p.1) else 0),
          ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.1) (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun j : Fin d => i ≠ j).card = d - 1 := by
        have h2 : (Finset.univ.filter fun j : Fin d => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [h2, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    have hsum_lam : ∑ i : Fin d, Real.negMulLog ((q / (d : ℝ)) * lam i) =
        (q / (d : ℝ)) * ∑ i : Fin d, Real.negMulLog (lam i) + Real.negMulLog (q / (d : ℝ)) := by
      calc ∑ i : Fin d, Real.negMulLog ((q / (d : ℝ)) * lam i)
          = ∑ i : Fin d, ((q / (d : ℝ)) * Real.negMulLog (lam i) + Real.negMulLog (q / (d : ℝ)) * lam i) :=
            Finset.sum_congr rfl fun i _ => negMulLog_mul_nonneg (div_nonneg hq0.le hd_pos.le) (hlam0 i)
        _ = (q / (d : ℝ)) * ∑ i : Fin d, Real.negMulLog (lam i) + Real.negMulLog (q / (d : ℝ)) * ∑ i : Fin d, lam i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = _ := by rw [hlam1, mul_one]
    rw [hsumB, hsum_lam]; ring
  -- Lower bound on entropy A via largest eigenvalue μ_max ∈ [1 - q, 1 - q + q/d]
  have hEntA : min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) / Real.log 2 ≤ entropy A := by
    have hHA := hA_psd.isHermitian
    rw [entropy_hermitian_eq_shannon hHA]; unfold shannon
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    have htrA : ∑ k : Fin d, hHA.eigenvalues k = 1 - q + q / (d : ℝ) := by
      have hw_tr : Matrix.trace (vecMulVec w (star w)) = 1 := by
        simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, w, Complex.star_def, Complex.conj_ofReal]
        have h1 : ∀ i : Fin d, (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := fun i => by
          norm_cast; exact Real.mul_self_sqrt (hlam0 i)
        simp_rw [h1, ← Complex.ofReal_sum, hlam1, Complex.ofReal_one]
      have hd_tr : Matrix.trace (Matrix.diagonal fun i => (lam i : ℂ)) = 1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, ← Complex.ofReal_sum, hlam1, Complex.ofReal_one]
      have htrC : Matrix.trace A = ((1 - q + q / (d : ℝ) : ℝ) : ℂ) := by
        simp only [A, Matrix.trace_add, Matrix.trace_smul, hw_tr, hd_tr, smul_eq_mul, mul_one]; push_cast; ring
      simpa [Complex.re_sum] using congr_arg Complex.re (hHA.trace_eq_sum_eigenvalues.symm.trans htrC)
    have hμ_le1 : ∀ k : Fin d, hHA.eigenvalues k ≤ 1 - q + q / (d : ℝ) := fun k => by
      rw [← htrA]; exact Finset.single_le_sum (fun j _ => hA_psd.eigenvalues_nonneg j) (Finset.mem_univ k)
    have htr_le1 : 1 - q + q / (d : ℝ) ≤ 1 := by
      have hqd : q / (d : ℝ) ≤ q := div_le_self hq0.le (by exact_mod_cast (by omega : 1 ≤ d))
      linarith
    -- Pick k0 maximizing hHA.eigenvalues
    obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image Finset.univ hHA.eigenvalues Finset.univ_nonempty
    -- Show 1 - q ≤ hHA.eigenvalues k0 via Rayleigh quotient at w
    have hk0_ge : 1 - q ≤ hHA.eigenvalues k0 := by
      let UA : Matrix (Fin d) (Fin d) ℂ := hHA.eigenvectorUnitary
      let y : Fin d → ℂ := UAᴴ *ᵥ w
      have hy_norm : ∑ k : Fin d, ‖y k‖ ^ 2 = 1 := by
        have h1 : ∑ k : Fin d, star (y k) * y k = ∑ i : Fin d, star (w i) * w i := by
          have hdot : star y ⬝ᵥ y = star w ⬝ᵥ ((UA * UAᴴ) *ᵥ w) := by
            have hstar_y : star y = star w ᵥ* UA := by
              ext k; simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul,
                Matrix.conjTranspose_apply, star_star]
            rw [hstar_y, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          rw [unitary_mul_conjTranspose hHA.eigenvectorUnitary.2, Matrix.one_mulVec] at hdot
          simpa [dotProduct] using hdot
        have hw_sum : ∑ i : Fin d, star (w i) * w i = 1 := by
          have : ∀ i : Fin d, star (w i) * w i = (lam i : ℂ) := fun i => by
            simp only [w, Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (hlam0 i)
          simp_rw [this, ← Complex.ofReal_sum, hlam1, Complex.ofReal_one]
        have hy_sq : ∀ k : Fin d, star (y k) * y k = ((‖y k‖ ^ 2 : ℝ) : ℂ) := fun k => by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
        rw [hw_sum] at h1; simp_rw [hy_sq, ← Complex.ofReal_sum] at h1
        exact Complex.ofReal_injective h1
      have hray_eq : (star w ⬝ᵥ (A *ᵥ w)).re = ∑ k : Fin d, ‖y k‖ ^ 2 * hHA.eigenvalues k := by
        have hdot : star w ⬝ᵥ (A *ᵥ w) = ∑ k : Fin d, ((‖y k‖ ^ 2 * hHA.eigenvalues k : ℝ) : ℂ) := by
          conv_lhs => rw [herm_spectral hHA]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change star w ⬝ᵥ (UA *ᵥ (Matrix.diagonal (fun k => (hHA.eigenvalues k : ℂ)) *ᵥ y)) = _
          rw [Matrix.dotProduct_mulVec]
          have hstar_y : star w ᵥ* UA = star y := by
            ext k; simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul,
              Matrix.conjTranspose_apply, star_star]
          rw [hstar_y]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsq : star (y k) * y k = ((‖y k‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
          calc star (y k) * ((hHA.eigenvalues k : ℂ) * y k)
              = (star (y k) * y k) * (hHA.eigenvalues k : ℂ) := by ring
            _ = _ := by rw [hsq]; push_cast; rfl
        rw [hdot, Complex.re_sum]; exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
      have hray_ge : 1 - q ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
        have hAw : star w ⬝ᵥ (A *ᵥ w) = ((1 - q : ℝ) : ℂ) +
            ((q / d : ℝ) : ℂ) * (∑ i : Fin d, ((lam i ^ 2 : ℝ) : ℂ)) := by
          have hw_sum : ∑ i : Fin d, star (w i) * w i = 1 := by
            have : ∀ i : Fin d, star (w i) * w i = (lam i : ℂ) := fun i => by
              simp only [w, Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (hlam0 i)
            simp_rw [this, ← Complex.ofReal_sum, hlam1, Complex.ofReal_one]
          simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
          congr 1
          · have hPw : vecMulVec w (star w) *ᵥ w = w := by
              ext i; simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
              have h1 : ∑ j : Fin d, w i * star (w j) * w j = w i * ∑ j : Fin d, star (w j) * w j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              rw [h1, hw_sum, mul_one]
            rw [hPw]
            change ((1 - q : ℝ) : ℂ) * ∑ x, star (w x) * w x = ((1 - q : ℝ) : ℂ)
            rw [hw_sum, mul_one]
          · congr 1
            simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hwi : star (w i) * w i = (lam i : ℂ) := by
              simp only [w, Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (hlam0 i)
            calc star (w i) * ((lam i : ℂ) * w i) = (star (w i) * w i) * (lam i : ℂ) := by ring
              _ = (lam i : ℂ) * (lam i : ℂ) := by rw [hwi]
              _ = _ := by push_cast; ring
        rw [hAw, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum]
        have hnn : 0 ≤ (q / (d : ℝ)) * ∑ i : Fin d, (((lam i ^ 2 : ℝ) : ℂ)).re :=
          mul_nonneg (div_nonneg hq0.le hd_pos.le) (Finset.sum_nonneg fun i _ => by rw [Complex.ofReal_re]; exact sq_nonneg _)
        linarith
      have hray_le : ∑ k : Fin d, ‖y k‖ ^ 2 * hHA.eigenvalues k ≤ hHA.eigenvalues k0 := by
        calc ∑ k : Fin d, ‖y k‖ ^ 2 * hHA.eigenvalues k
            ≤ ∑ k : Fin d, ‖y k‖ ^ 2 * hHA.eigenvalues k0 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk0_max k (Finset.mem_univ k)) (sq_nonneg _)
          _ = hHA.eigenvalues k0 := by rw [← Finset.sum_mul, hy_norm, one_mul]
      linarith
    -- Concavity of negMulLog on [1 - q, 1 - q + q/d]
    have hconc_k0 : min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) ≤
        Real.negMulLog (hHA.eigenvalues k0) := by
      let t : ℝ := (hHA.eigenvalues k0 - (1 - q)) / (q / (d : ℝ))
      have hqd_pos : 0 < q / (d : ℝ) := div_pos hq0 hd_pos
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hqd_pos.le
      have ht1 : t ≤ 1 := (div_le_one hqd_pos).mpr (by linarith [hμ_le1 k0])
      have hcomb : (1 - t) * (1 - q) + t * (1 - q + q / (d : ℝ)) = hHA.eigenvalues k0 := by
        simp only [t]; field_simp [hqd_pos.ne']; ring
      have hc := Real.concaveOn_negMulLog.2
        (show (1 - q : ℝ) ∈ Set.Ici 0 by simp; linarith)
        (show (1 - q + q / (d : ℝ) : ℝ) ∈ Set.Ici 0 by simp; linarith)
        (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      have hmin1 : (1 - t) * min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) ≤
          (1 - t) * Real.negMulLog (1 - q) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have hmin2 : t * min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) ≤
          t * Real.negMulLog (1 - q + q / (d : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
    have hsingle : Real.negMulLog (hHA.eigenvalues k0) ≤ ∑ k : Fin d, Real.negMulLog (hHA.eigenvalues k) :=
      Finset.single_le_sum (fun k _ => Real.negMulLog_nonneg (hA_psd.eigenvalues_nonneg k) ((hμ_le1 k).trans htr_le1))
        (Finset.mem_univ k0)
    exact hconc_k0.trans hsingle
  -- Combine all bounds
  have hHρ_le : entropy ρ ≤ Real.logb 2 d := by simpa using (entropy_bounds_of_density hρ).2
  have hHΦ_le : entropy (Φ ρ) ≤ Real.logb 2 d := by
    simpa using (entropy_bounds_of_density (isDensity_channelOf _ (isIsometry_depolKraus q hq0.le hq1.le (by omega)) hρ)).2
  have hcoeff : 0 ≤ 1 - ((d - 1 : ℕ) : ℝ) * (q / (d : ℝ)) := by
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    have h1 : 1 - ((d : ℝ) - 1) * (q / (d : ℝ)) = 1 - q + q / (d : ℝ) := by field_simp [hd_pos.ne']; ring
    linarith [div_nonneg hq0.le hd_pos.le]
  have hcoeff_eq : 1 - ((d - 1 : ℕ) : ℝ) * (q / (d : ℝ)) = 1 - q + q / (d : ℝ) := by
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]; field_simp [hd_pos.ne']; ring
  have hmul_Hρ : (1 - ((d - 1 : ℕ) : ℝ) * (q / (d : ℝ))) * entropy ρ ≤
      (1 - q + q / (d : ℝ)) * Real.logb 2 d := by
    rw [← hcoeff_eq]; exact mul_le_mul_of_nonneg_left hHρ_le hcoeff
  rw [hM_ent, hM_split, hEntB]
  linarith

/-! ## Section 5: Main theorem `PrivCapNonAdd.depol_gap` -/

/-- arXiv:0903.4308v2, p. 3: for the depolarizing channel `𝒟_q(ρ) = (1 − q)ρ + q 𝟙/d` on `ℂ^d`,
`q ∈ [0, 1]`, the gap `Q_E(𝒟_q) − C(𝒟_q)` tends to `½ H(q, 1 − q)` as `d → ∞`
(`H(q, 1 − q)` the binary entropy in bits). -/
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun d : ℕ => QE (channelOf (krausIso (depolKraus q d))) - (depol q d).capC) atTop
      (𝓝 (binEntropy q / 2)) := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    have hbin : binEntropy 0 / 2 = 0 := by simp [binEntropy]
    rw [hbin]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact (depol_gap_zero hd).symm
  · by_cases hq_one : q = 1
    · subst hq_one
      have hbin : binEntropy 1 / 2 = 0 := by simp [binEntropy]
      rw [hbin]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact (depol_gap_one hd).symm
    · have hq0' : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      have hq1' : q < 1 := lt_of_le_of_ne hq1 hq_one
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      -- Auxiliary limits as d : ℕ → ∞
      have hcast : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
      have hq_div_d : Tendsto (fun d : ℕ => q / (d : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul q
      have hq_div_d2 : Tendsto (fun d : ℕ => q / (d : ℝ) ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun d : ℕ => (d : ℝ)⁻¹ * (d : ℝ)⁻¹) atTop (𝓝 (0 * 0)) := hinv.mul hinv
        simpa [div_eq_mul_inv, sq, mul_zero] using hsq.const_mul q
      have hlog_div_d : Tendsto (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
        simpa [Function.comp_def] using h1
      have hlog_div_d2 : Tendsto (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ => (Real.log (d : ℝ) / (d : ℝ)) * (d : ℝ)⁻¹) atTop (𝓝 (0 * 0)) :=
          hlog_div_d.mul hinv
        simpa [div_eq_mul_inv, sq, mul_assoc] using h1
      have hd1_div_d : Tendsto (fun d : ℕ => ((d : ℝ) - 1) / (d : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun d : ℕ => (1 : ℝ) - (d : ℝ)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with d hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]
      have hd2_div_d2 : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2) atTop (𝓝 1) := by
        have hsq : Tendsto (fun d : ℕ => (d : ℝ)⁻¹ * (d : ℝ)⁻¹) atTop (𝓝 (0 * 0)) := hinv.mul hinv
        have h1 : Tendsto (fun d : ℕ => (1 : ℝ) - (d : ℝ)⁻¹ * (d : ℝ)⁻¹) atTop (𝓝 (1 - 0 * 0)) :=
          tendsto_const_nhds.sub hsq
        rw [mul_zero, sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with d hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]
      have hnml1 : Tendsto (fun d : ℕ => Real.negMulLog (1 - q + q / (d : ℝ))) atTop (𝓝 (Real.negMulLog (1 - q))) := by
        simpa [Function.comp_def] using Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_const_nhds.add hq_div_d)
      have hnml2 : Tendsto (fun d : ℕ => Real.negMulLog (1 - q + q / (d : ℝ) ^ 2)) atTop (𝓝 (Real.negMulLog (1 - q))) := by
        simpa [Function.comp_def] using Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_const_nhds.add hq_div_d2)
      -- Lower bound sequence L(d) → binEntropy q / 2
      let L : ℕ → ℝ := fun d =>
        (Real.negMulLog (1 - q + q / (d : ℝ)) + ((d : ℝ) - 1) / (d : ℝ) * Real.negMulLog q -
          q * (Real.log (d : ℝ) / (d : ℝ))) / Real.log 2 -
        (Real.negMulLog (1 - q + q / (d : ℝ) ^ 2) + ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 * Real.negMulLog q -
          2 * q * (Real.log (d : ℝ) / (d : ℝ) ^ 2)) / (2 * Real.log 2)
      -- Upper bound sequence U(d) → binEntropy q / 2
      let U : ℕ → ℝ := fun d =>
        (((d : ℝ) - 1) / (d : ℝ) * Real.negMulLog q + 2 * Real.negMulLog (1 - q + q / (d : ℝ)) -
          min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ)))) / (2 * Real.log 2)
      have hL_tend : Tendsto L atTop (𝓝 (binEntropy q / 2)) := by
        have h1 : Tendsto L atTop (𝓝 ((Real.negMulLog (1 - q) + 1 * Real.negMulLog q - q * 0) / Real.log 2 -
            (Real.negMulLog (1 - q) + 1 * Real.negMulLog q - 2 * q * 0) / (2 * Real.log 2))) :=
          (((hnml1.add (hd1_div_d.mul tendsto_const_nhds)).sub (hlog_div_d.const_mul q)).div_const (Real.log 2)).sub
            (((hnml2.add (hd2_div_d2.mul tendsto_const_nhds)).sub (hlog_div_d2.const_mul (2 * q))).div_const (2 * Real.log 2))
        have heq : (Real.negMulLog (1 - q) + 1 * Real.negMulLog q - q * 0) / Real.log 2 -
            (Real.negMulLog (1 - q) + 1 * Real.negMulLog q - 2 * q * 0) / (2 * Real.log 2) = binEntropy q / 2 := by
          unfold binEntropy; ring
        rwa [heq] at h1
      have hU_tend : Tendsto U atTop (𝓝 (binEntropy q / 2)) := by
        have hmin : Tendsto (fun d : ℕ => min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))))
            atTop (𝓝 (min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q)))) :=
          tendsto_const_nhds.min hnml1
        have h1 : Tendsto U atTop (𝓝 ((1 * Real.negMulLog q + 2 * Real.negMulLog (1 - q) -
            min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q))) / (2 * Real.log 2))) :=
          (((hd1_div_d.mul tendsto_const_nhds).add (hnml1.const_mul 2)).sub hmin).div_const (2 * Real.log 2)
        have heq : (1 * Real.negMulLog q + 2 * Real.negMulLog (1 - q) -
            min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q))) / (2 * Real.log 2) = binEntropy q / 2 := by
          simp only [min_self]; unfold binEntropy; ring
        rwa [heq] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tend hU_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with d hd
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hcap := PrivCapNonAdd.depol_capC_eq hq0' hq1' hd
        have hlo := depol_QE_lower hq0' hq1' hd
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hd2_sub : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2), Nat.cast_pow, Nat.cast_one]
        have hnml_qd : Real.negMulLog (q / (d : ℝ)) =
            (Real.negMulLog q + q * Real.log (d : ℝ)) / (d : ℝ) := by
          simp only [Real.negMulLog, Real.log_div hq0'.ne' hd_pos.ne']; field_simp [hd_pos.ne']; ring
        have hnml_qd2 : Real.negMulLog (q / (d : ℝ) ^ 2) =
            (Real.negMulLog q + 2 * q * Real.log (d : ℝ)) / (d : ℝ) ^ 2 := by
          have hd2_ne : ((d : ℝ) ^ 2) ≠ 0 := by positivity
          simp only [Real.negMulLog, Real.log_div hq0'.ne' hd2_ne, Real.log_pow, Nat.cast_ofNat]
          field_simp [hd2_ne]; ring
        have hL_eq : L d =
            (Real.negMulLog (1 - q + q / (d : ℝ)) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ))) / Real.log 2 -
            (Real.negMulLog (1 - q + q / (d : ℝ) ^ 2) + ((d ^ 2 - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ) ^ 2)) /
              (2 * Real.log 2) := by
          simp only [L]; rw [hd_sub, hd2_sub, hnml_qd, hnml_qd2]
          field_simp [hd_pos.ne', hlog2.ne']; ring
        linarith
      · filter_upwards [eventually_ge_atTop 2] with d hd
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hcap := PrivCapNonAdd.depol_capC_eq hq0' hq1' hd
        have hup := depol_QE_upper hq0' hq1' hd
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hnml_qd : Real.negMulLog (q / (d : ℝ)) =
            (Real.negMulLog q + q * Real.log (d : ℝ)) / (d : ℝ) := by
          simp only [Real.negMulLog, Real.log_div hq0'.ne' hd_pos.ne']; field_simp [hd_pos.ne']; ring
        have hU_eq : U d =
            ((2 - q + q / (d : ℝ)) * Real.logb 2 d -
              ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ)) / Real.log 2 -
              min (Real.negMulLog (1 - q)) (Real.negMulLog (1 - q + q / (d : ℝ))) / Real.log 2) / 2 -
            (Real.logb 2 d -
              (Real.negMulLog (1 - q + q / (d : ℝ)) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / (d : ℝ))) / Real.log 2) := by
          simp only [U, Real.logb]; rw [hd_sub, hnml_qd]
          field_simp [hd_pos.ne', hlog2.ne']; ring
        linarith
