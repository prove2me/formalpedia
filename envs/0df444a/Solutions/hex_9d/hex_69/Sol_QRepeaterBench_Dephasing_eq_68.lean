-- Prove2me | solution 1 for QRepeaterBench.Dephasing.eq_68
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:05:10.333637+00:00
-- url     : https://prove2.me/submissions/e78d330d-1037-461c-8aa8-5cc24991ddf0

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal ComplexOrder

noncomputable section

namespace QRepeaterBench.Dephasing

lemma unit_L {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma unit_R {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

def conjAlg {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_one' := by simp [unit_R hU]
  map_mul' a b := by
    have h2 : U * a * Uᴴ * (U * b * Uᴴ) = U * a * (Uᴴ * U) * b * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h2, unit_L hU]; simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, unit_R hU]

lemma spec_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (x : ℝ)
    (hx : x ∈ spectrum ℝ (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)) : ∃ i, s i = x := by
  by_contra hne
  push Not at hne
  refine hx ?_
  show IsUnit (algebraMap ℝ (Matrix ι ι ℂ) x - _)
  have hUu : IsUnit U := ⟨⟨U, Uᴴ, unit_R hU, unit_L hU⟩, rfl⟩
  have hUu' : IsUnit Uᴴ := ⟨⟨Uᴴ, U, unit_L hU, unit_R hU⟩, rfl⟩
  have : algebraMap ℝ (Matrix ι ι ℂ) x - U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((x : ℂ) - (s i : ℂ))) * Uᴴ := by
    have h1 : algebraMap ℝ (Matrix ι ι ℂ) x = U * Matrix.diagonal (fun _ => (x : ℂ)) * Uᴴ := by
      have : Matrix.diagonal (fun _ : ι => (x : ℂ)) = algebraMap ℝ (Matrix ι ι ℂ) x := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Matrix.diagonal_apply, hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [this, Algebra.algebraMap_eq_smul_one]; simp [unit_R hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [this]
  refine (hUu.mul ?_).mul hUu'
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine IsUnit.mk0 _ ?_
  intro h0
  apply hne i
  have : (x : ℂ) = (s i : ℂ) := sub_eq_zero.mp h0
  exact_mod_cast this.symm

lemma cfc_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (s i) : ℂ)) * Uᴴ := by
  set A := U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ with hA
  have hAh : IsSelfAdjoint A := by
    show star A = A
    have : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
    simp [hA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, this]
  classical
  let S : Finset ℝ := Finset.univ.image s
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ i, p.eval (s i) = f (s i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f Function.injective_id.injOn
      (Finset.mem_image_of_mem s (Finset.mem_univ i))
    simpa [p] using this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    apply cfc_congr
    intro x hx
    obtain ⟨i, hi⟩ := spec_sub U hU s x hx
    subst hi; exact (hp i).symm
  rw [h1, cfc_polynomial p A hAh]
  have h2 : A = conjAlg U hU ((Matrix.diagonalAlgHom ℝ : (ι → ℂ) →ₐ[ℝ] Matrix ι ι ℂ) (fun i => (s i : ℂ))) := by
    simp [conjAlg, hA]
  rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  have h3 : ∀ j, Polynomial.aeval ((s j : ℝ) : ℂ) p = ((f (s j) : ℝ) : ℂ) := fun j => by
    rw [← hp j]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (s j) p
  simp [conjAlg, h3]


lemma psd_col_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (j : ι)
    (hj : M j j = 0) : M *ᵥ (Pi.single j 1) = 0 := by
  rw [← hM.dotProduct_mulVec_zero_iff]
  simp [Matrix.mulVec_single_one, dotProduct, Pi.single_apply, hj]

lemma ker_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℝ)
    (hsupp : ∀ i, s i = 0 → (Uᴴ * ρ * U) i i = 0) :
    LinearMap.ker (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  set w := Uᴴ *ᵥ v with hw
  have hv' : v = U *ᵥ w := by rw [hw, Matrix.mulVec_mulVec, unit_R hU, Matrix.one_mulVec]
  have hUs : Uᴴ * (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) = Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_L hU, Matrix.one_mul]
  have hD : Matrix.diagonal (fun i => (s i : ℂ)) *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_mulVec, ← hUs, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hρ' : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have h1 : (Uᴴ * ρ * U) *ᵥ w = 0 := by
    have hw' : w = ∑ j, w j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      ext k; simp [Pi.single_apply]
    rw [hw', Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.mulVec_smul]
    by_cases hwj : w j = 0
    · simp [hwj]
    · have : (s j : ℂ) * w j = 0 := by
        have := congrFun hD j
        simpa [Matrix.mulVec_diagonal] using this
      have hsj : s j = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact_mod_cast h
        · exact absurd h hwj
      rw [psd_col_zero hρ' j (hsupp j hsj)]; simp
  have h2 : ρ *ᵥ v = U *ᵥ ((Uᴴ * ρ * U) *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_R hU, Matrix.one_mul]
    rw [hv', Matrix.mulVec_mulVec]
  rw [h2, h1, Matrix.mulVec_zero]


lemma vn_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = -Real.log 2 * QAlgorithms.vnEntropy ρ := by
  have h : (fun x : ℝ => x * Real.logb 2 x) = fun x => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x; show x * (Real.log x / Real.log 2) = _; ring
  have hl : Real.log 2 ≠ 0 := by positivity
  unfold QAlgorithms.vnEntropy
  have hρ' : IsSelfAdjoint ρ := hρ
  rw [h, cfc_const_mul (Real.log 2)⁻¹ (fun x : ℝ => x * Real.log x) ρ (Real.continuous_mul_log.continuousOn)]
  simp only [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  field_simp

end QRepeaterBench.Dephasing

open QRepeaterBench.Dephasing

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ) (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℝ) (hσU : σ = U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) (hsupp : ∀ i, s i = 0 → (Uᴴ * ρ * U) i i = 0) : QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits ρ σ = ENNReal.ofReal (-QAlgorithms.vnEntropy ρ - ∑ i, ((Uᴴ * ρ * U) i i).re * Real.logb 2 (s i)) := by
  unfold QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits
  rw [dif_pos ⟨hρ, hσ⟩]
  unfold QAlgorithms.QuantumLoss.umegakiEntropy
  rw [if_pos (hσU ▸ ker_le ρ hρ.1 U hU s hsupp)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← ENNReal.ofReal_div_of_pos hl]
  congr 1
  rw [hσU, cfc_conj U hU s Real.log]
  have htr : (ρ * (U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ)) * Uᴴ)).trace
      = ∑ i, (Uᴴ * ρ * U) i i * ((Real.log (s i) : ℝ) : ℂ) := by
    have : ρ * (U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ)) * Uᴴ)
        = (ρ * U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ))) * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Matrix.trace_sub, Complex.sub_re, vn_eq_cfc ρ hρ.1.isHermitian, htr, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [sub_div, Finset.sum_div]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl; intro i _; rw [Real.logb]; ring

