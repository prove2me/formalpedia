-- Prove2me | solution 1 for ChoiAlmostIID.example_c
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:07.589118+00:00
-- url     : https://prove2.me/submissions/9a75b8e0-5fca-4dfc-9adb-075de8e7b283

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ExC

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

private lemma piTensor_mul' {n : ℕ} (M : Fin n → Matrix c b ℂ) (M' : Fin n → Matrix b a ℂ) :
    piTensor M * piTensor M' = piTensor (fun i => M i * M' i) := by
  ext y x
  simp only [Matrix.mul_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma piTensor_conjTranspose' {n : ℕ} (M : Fin n → Matrix c a ℂ) :
    (piTensor M)ᴴ = piTensor (fun i => (M i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piTensor, Matrix.of_apply]
  rw [star_prod]

private lemma piTensor_one'' {n : ℕ} (M : Fin n → Matrix a a ℂ) (hM : ∀ i, M i = 1) :
    piTensor M = 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, hM, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma piTensor_zero' {n : ℕ} (M : Fin n → Matrix c a ℂ) (i : Fin n) (hM : M i = 0) :
    piTensor M = 0 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hM]; rfl)

private lemma mul_single_mul_apply' (K : Matrix b a ℂ) (u v : a) (y y' : b) :
    (K * Matrix.single u v (1 : ℂ) * Kᴴ) y y' = K y u * star (K y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

private lemma permMat_mulVec' {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → c) → ℂ) :
    permMat (c := c) π *ᵥ f = fun x => f (x ∘ π) := by
  ext x
  simp [permMat, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']

private lemma sqrt2_inv_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

private lemma star_sqrt2_inv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

private lemma exV_isom : exVᴴ * exV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exV, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma exW_isom : exWᴴ * exW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exW, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma exV_exW : exVᴴ * exW = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exV, exW, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma exW_exV : exWᴴ * exV = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exV, exW, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `K = (1/√2)(W ⊗ V − V ⊗ W)` as a combination of site-wise tensor products. -/
private lemma exK_eq : exK = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (piTensor ![exW, exV] - piTensor ![exV, exW]) := by
  ext y x
  simp [exK, piTensor, Fin.prod_univ_two, mul_sub]

private lemma exK_isom : exKᴴ * exK = 1 := by
  rw [exK_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    star_sqrt2_inv, sqrt2_inv_sq, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, piTensor_conjTranspose', piTensor_conjTranspose', piTensor_mul',
    piTensor_mul', piTensor_mul', piTensor_mul']
  have h11 : piTensor (fun i => (![exW, exV] i)ᴴ * ![exW, exV] i) = 1 :=
    piTensor_one'' _ (fun i => by fin_cases i <;> simp [exV_isom, exW_isom])
  have h22 : piTensor (fun i => (![exV, exW] i)ᴴ * ![exV, exW] i) = 1 :=
    piTensor_one'' _ (fun i => by fin_cases i <;> simp [exV_isom, exW_isom])
  have h12 : piTensor (fun i => (![exW, exV] i)ᴴ * ![exV, exW] i) = 0 :=
    piTensor_zero' _ 0 (by simp [exW_exV])
  have h21 : piTensor (fun i => (![exV, exW] i)ᴴ * ![exW, exV] i) = 0 :=
    piTensor_zero' _ 0 (by simp [exV_exW])
  rw [h11, h22, h12, h21]
  rw [sub_zero, zero_sub, sub_neg_eq_add, smul_add, ← two_smul ℂ ((2 : ℂ)⁻¹ • (1 : Matrix _ _ ℂ))]
  rw [smul_smul]; norm_num

private lemma permMat_one' {n : ℕ} : permMat (c := c) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp only [permMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h']
    rfl

private lemma permConj_ketBra {n : ℕ} (π : Equiv.Perm (Fin n)) (f : (Fin n → c) → ℂ) :
    permConj π (ketBra f f) = ketBra (fun x => f (x ∘ π)) (fun x => f (x ∘ π)) := by
  ext z z'
  simp only [permConj, permMat, ketBra, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  simp [ite_mul, Finset.sum_ite_eq']

private lemma perm_fin_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π; decide

end ExC

open ExC in
/-- Example (c) (Section 3.2), Eq. (64), p. 14 (coherent superposition of defects): with
`A = E = ℂ²`, `V|ψ⟩ = |ψ⟩|0⟩`, `W|ψ⟩ = |ψ⟩|1⟩` and `K = (1/√2)(W ⊗ V − V ⊗ W) : A² → (A ⊗ E)²`, the
channel `K(·)K†` is `(2 1)`-Choi-almost-iid along `V(·)V†`. -/
theorem solution : IsChoiAlmostIID 2 1 (adMap exV) (adMap exK) := by
  refine ⟨⟨{ ι := Unit, K := fun _ => exK, complete := by simp [exK_isom] }, fun X => by
    simp [adMap, WildeQIT.QChannel.apply]⟩, ?_⟩
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  have hss : star s * s = (2 : ℂ)⁻¹ := by rw [hs, star_sqrt2_inv, sqrt2_inv_sq]
  have hss' : s * s = (2 : ℂ)⁻¹ := by rw [hs, sqrt2_inv_sq]
  have hstar : star s = s := by rw [hs, star_sqrt2_inv]
  let θ : ((Fin 2 × Fin 2) × Fin 2) × Unit → ℂ := fun p => s * exV p.1.1 p.1.2
  let ω₀ : ((Fin 2 × Fin 2) × Fin 2) × Unit → ℂ := fun p => s * exW p.1.1 p.1.2
  let κ : (Fin 2 → ((Fin 2 × Fin 2) × Fin 2) × Unit) → ℂ :=
    fun z => (2 : ℂ)⁻¹ * exK (fun i => (z i).1.1) (fun i => (z i).1.2)
  refine ⟨Unit, inferInstance, inferInstance, θ, ketBra κ κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unit vector
    show ∑ p, star (θ p) * θ p = 1
    simp only [θ, star_mul, hstar]
    simp [exV, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hss']
    norm_num
  · -- purification of `J(V(·)V†)`
    ext p p'
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, choi, adMap, mul_single_mul_apply', θ, star_mul, hstar]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Fintype.card_fin, Nat.cast_ofNat]
    rw [← hss']
    ring
  · -- density operator
    refine ⟨Matrix.posSemidef_vecMulVec_self_star κ, ?_⟩
    show ∑ z, κ z * star (κ z) = 1
    let e : (Fin 2 → ((Fin 2 × Fin 2) × Fin 2) × Unit) ≃
        (Fin 2 → Fin 2 × Fin 2) × (Fin 2 → Fin 2) :=
      { toFun := fun z => (fun i => (z i).1.1, fun i => (z i).1.2)
        invFun := fun p i => ((p.1 i, p.2 i), ())
        left_inv := fun z => rfl
        right_inv := fun p => rfl }
    rw [← e.symm.sum_comp]
    have h1 : ∀ x, ∑ y, star (exK y x) * exK y x = 1 := by
      intro x
      have := congrFun (congrFun exK_isom x) x
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    calc ∑ p, κ (e.symm p) * star (κ (e.symm p))
        = ∑ p : (Fin 2 → Fin 2 × Fin 2) × (Fin 2 → Fin 2),
            (4 : ℂ)⁻¹ * (star (exK p.1 p.2) * exK p.1 p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          show (2 : ℂ)⁻¹ * exK p.1 p.2 * star ((2 : ℂ)⁻¹ * exK p.1 p.2) = _
          rw [star_mul, star_inv₀, star_ofNat]
          ring
      _ = (4 : ℂ)⁻¹ * ∑ x, ∑ y, star (exK y x) * exK y x := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      _ = 1 := by
          simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          norm_num [Fintype.card_fun]
  · -- partial trace over the environments
    ext x y
    simp only [trEn, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, choiSites,
      adMap, mul_single_mul_apply']
    rw [Fintype.sum_unique]
    show (2 : ℂ)⁻¹ * exK (fun i => (x i).1) (fun i => (x i).2) *
        star ((2 : ℂ)⁻¹ * exK (fun i => (y i).1) (fun i => (y i).2)) = _
    rw [star_mul, star_inv₀, star_ofNat]
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  · -- permutation invariance
    intro π
    rw [permConj_ketBra]
    rcases perm_fin_two π with rfl | rfl
    · rfl
    · have hsw : (fun x => κ (x ∘ (Equiv.swap (0 : Fin 2) 1))) = -κ := by
        funext z
        simp only [κ, exK, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Matrix.of_apply, Pi.neg_apply]
        ring
      rw [hsw]
      ext z z'
      simp [ketBra, Matrix.vecMulVec_apply]
  · -- support in the span of the defect set
    have h : (2 : ℕ) = (2 - 1) + 1 := by norm_num
    let ω : (Fin 1 → ((Fin 2 × Fin 2) × Fin 2) × Unit) → ℂ := fun u => ω₀ (u 0)
    let F : (Fin 2 → ((Fin 2 × Fin 2) × Fin 2) × Unit) → ℂ := fun x =>
      (∏ i, θ ((splitAt h (((Fin 2 × Fin 2) × Fin 2) × Unit) x).1 i)) *
        ω (splitAt h (((Fin 2 × Fin 2) × Fin 2) × Unit) x).2
    have hF : ∀ x, F x = θ (x 0) * ω₀ (x 1) := fun x => by
      show (∏ i : Fin 1, θ ((splitAt h (((Fin 2 × Fin 2) × Fin 2) × Unit) x).1 i)) *
        ω₀ ((splitAt h (((Fin 2 × Fin 2) × Fin 2) × Unit) x).2 0) = _
      rw [Fin.prod_univ_one]
      rfl
    have hf1 : permMat (c := ((Fin 2 × Fin 2) × Fin 2) × Unit) (1 : Equiv.Perm (Fin 2)) *ᵥ F ∈
        defectSet 2 (2 - 1) θ := ⟨1, h, 1, ω, rfl⟩
    have hf2 : permMat (c := ((Fin 2 × Fin 2) × Fin 2) × Unit) (Equiv.swap 0 1) *ᵥ F ∈
        defectSet 2 (2 - 1) θ := ⟨1, h, Equiv.swap 0 1, ω, rfl⟩
    have hκ : κ = s • (permMat (c := ((Fin 2 × Fin 2) × Fin 2) × Unit) (Equiv.swap 0 1) *ᵥ F -
        permMat (c := ((Fin 2 × Fin 2) × Fin 2) × Unit) (1 : Equiv.Perm (Fin 2)) *ᵥ F) := by
      rw [permMat_mulVec', permMat_mulVec']
      funext z
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hF, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.coe_one, id]
      simp only [κ, θ, ω₀, exK, Matrix.of_apply]
      rw [← hss']
      ring
    have hmem : κ ∈ Submodule.span ℂ (defectSet 2 (2 - 1) θ) := by
      rw [hκ]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.subset_span hf2) (Submodule.subset_span hf1))
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, ketBra, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem _ _ hmem
