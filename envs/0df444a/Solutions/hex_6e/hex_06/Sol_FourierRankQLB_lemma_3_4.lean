-- Prove2me | solution 1 for FourierRankQLB.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:15:34.502975+00:00
-- url     : https://prove2.me/submissions/44a8b7b2-665c-43c3-aac7-47ed33d3a2e2

import Mathlib
import Definitions.hex_c9.hex_cf.Def_FourierRankQLB_Vr
import Definitions.hex_ec.hex_06.Def_FourierRankQLB_Ar

open MeasureTheory
open scoped Matrix

namespace FourierRankQLB.Aux34

open FourierRankQLB

/-- The determinant on `O(n)`, as a complex-valued function. -/
noncomputable def detC (n : ℕ) (Q : Od n) : ℂ := (((Q : Matrix (Fin n) (Fin n) ℝ).det : ℝ) : ℂ)

theorem det_sq_eq_one (n : ℕ) (Q : Od n) : ((Q : Matrix (Fin n) (Fin n) ℝ).det) ^ 2 = 1 := by
  have h : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin n) (R := ℝ)).mp Q.2
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
  rw [sq]
  exact h2

theorem norm_detC (n : ℕ) (Q : Od n) : ‖detC n Q‖ = 1 := by
  unfold detC
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := det_sq_eq_one n Q
  have h0 := abs_nonneg ((Q : Matrix (Fin n) (Fin n) ℝ).det)
  have h1 : |(Q : Matrix (Fin n) (Fin n) ℝ).det| ^ 2 = 1 := by rw [sq_abs]; exact h
  nlinarith

theorem continuous_detC (n : ℕ) : Continuous (detC n) :=
  Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_det)

/-- Part (23): a low-rank frequency is orthogonal to the determinant. -/
theorem part1 {n : ℕ} (Ξ : Matrix (Fin n) (Fin n) ℝ) (hΞ : Ξ.rank < n) :
    ∫ Q : Od n, detC n Q * chi Ξ Q ∂haarO n = 0 := by
  classical
  -- a nonzero vector `v` with `Ξᵀ v = 0`
  have hdet : Ξᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    by_contra h
    have hu : IsUnit Ξ := (Matrix.isUnit_iff_isUnit_det Ξ).mpr (Ne.isUnit h)
    have := Matrix.rank_of_isUnit Ξ hu
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvv : 0 < v ⬝ᵥ v := by
    have h1 : v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_self_eq_zero.mp h)
    have h2 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact lt_of_le_of_ne h2 (Ne.symm h1)
  -- the reflection `R = I - 2 v vᵀ / (vᵀ v)`
  set c : ℝ := 2 / (v ⬝ᵥ v) with hc
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v with hP
  set R : Matrix (Fin n) (Fin n) ℝ := 1 - c • P with hR
  have hPT : Pᵀ = P := by rw [hP, Matrix.transpose_vecMulVec]
  have hRT : Rᵀ = R := by
    rw [hR, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hPT]
  have hPP : P * P = (v ⬝ᵥ v) • P := by
    ext i j
    simp only [hP, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct,
      smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcc : c * c * (v ⬝ᵥ v) = 2 * c := by
    rw [hc]; field_simp
  have hRR : R * R = 1 := by
    have e1 : R * R = 1 - (2 * c - c * c * (v ⬝ᵥ v)) • P := by
      rw [hR, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.smul_mul,
        Matrix.mul_smul, hPP, smul_smul, smul_smul, sub_smul, two_mul, add_smul]
      abel
    rw [e1, hcc, sub_self, zero_smul, sub_zero]
  have hRmem : R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, hRT, hRR]
  have hRdet : R.det = -1 := by
    have h1 : R = 1 + Matrix.replicateCol Unit (-c • v) * Matrix.replicateRow Unit v := by
      rw [← Matrix.vecMulVec_eq Unit, hR, hP, sub_eq_add_neg]
      congr 1
      ext i j
      simp [Matrix.vecMulVec_apply]
      ring
    rw [h1, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
    rw [neg_mul, hc, div_mul_cancel₀ _ hvv.ne']
    norm_num
  have hPΞ : P * Ξ = 0 := by
    have hv' : ∀ j, ∑ k, v k * Ξ k j = 0 := by
      intro j
      have := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro k _
      ring
    ext i j
    simp only [hP, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, mul_assoc,
      ← Finset.mul_sum, hv' j, mul_zero]
  have hΞR : Ξᵀ * R = Ξᵀ := by
    have h1 : R * Ξ = Ξ := by
      rw [hR, sub_mul, one_mul, Matrix.smul_mul, hPΞ, smul_zero, sub_zero]
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, hRT] at h2
    exact h2
  -- the group element and the transformation of the integrand
  set Rg : Od n := ⟨R, hRmem⟩ with hRg
  have hchi : ∀ Q : Od n, chi Ξ (Rg * Q) = chi Ξ Q := by
    intro Q
    unfold chi
    have hcoe : ((Rg * Q : Od n) : Matrix (Fin n) (Fin n) ℝ) = R * (Q : Matrix (Fin n) (Fin n) ℝ) :=
      rfl
    rw [hcoe, ← Matrix.mul_assoc, hΞR]
  have hdetR : ∀ Q : Od n, detC n (Rg * Q) = -detC n Q := by
    intro Q
    unfold detC
    have hcoe : ((Rg * Q : Od n) : Matrix (Fin n) (Fin n) ℝ) = R * (Q : Matrix (Fin n) (Fin n) ℝ) :=
      rfl
    rw [hcoe, Matrix.det_mul, hRdet]
    push_cast
    ring
  have hinv := integral_mul_left_eq_self (μ := haarO n) (fun Q => detC n Q * chi Ξ Q) Rg
  simp only [hchi, hdetR, neg_mul, integral_neg] at hinv
  linear_combination (-1 / 2 : ℂ) * hinv

/-- The determinant as an element of `L²(O(n))`. -/
theorem memLp_detC (n : ℕ) (p : ENNReal) : MemLp (detC n) p (haarO n) :=
  MemLp.of_bound (continuous_detC n).aestronglyMeasurable 1
    (ae_of_all _ fun Q => (norm_detC n Q).le)

/-- Part (24) in `L²`: orthogonality to `V_{n-1}`. -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) (f : Lp ℂ 2 (haarO n)) (hf : f ∈ Vr n (n - 1)) :
    ∫ Q : Od n, detC n Q * f Q ∂haarO n = 0 := by
  set g : Lp ℂ 2 (haarO n) := (memLp_detC n 2).toLp (detC n) with hg
  set Λ : Lp ℂ 2 (haarO n) →L[ℂ] ℂ := innerSL ℂ g with hΛ
  have hΛf : ∀ h : Lp ℂ 2 (haarO n), Λ h = ∫ Q : Od n, detC n Q * h Q ∂haarO n := by
    intro h
    rw [hΛ, innerSL_apply_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_detC n 2).coeFn_toLp] with Q hQ
    rw [hg, hQ, RCLike.inner_apply']
    congr 1
    unfold detC
    exact Complex.conj_ofReal _
  have hle : Vr n (n - 1) ≤ Λ.ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker Λ)
    rw [Submodule.span_le]
    rintro h ⟨Ξ, hΞ, hh⟩
    show Λ h = 0
    rw [hΛf]
    have hrank : Ξ.rank < n := by omega
    rw [← part1 Ξ hrank]
    apply integral_congr_ae
    filter_upwards [hh] with Q hQ
    rw [hQ]
  have := hle hf
  rw [LinearMap.mem_ker] at this
  rw [← hΛf]
  exact this

/-- Part (24) in `L¹`: orthogonality to `A_{n-1}`. -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) (f : Lp ℂ 1 (haarO n)) (hf : f ∈ Ar n (n - 1)) :
    ∫ Q : Od n, detC n Q * f Q ∂haarO n = 0 := by
  have hmeas : AEStronglyMeasurable (detC n) (haarO n) := (continuous_detC n).aestronglyMeasurable
  have hbd : ∀ᵐ Q ∂haarO n, ‖detC n Q‖ ≤ 1 := ae_of_all _ fun Q => (norm_detC n Q).le
  have hint : ∀ h : Lp ℂ 1 (haarO n), Integrable (fun Q => detC n Q * h Q) (haarO n) :=
    fun h => (L1.integrable_coeFn h).bdd_mul hmeas hbd
  let L : Lp ℂ 1 (haarO n) →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ Q : Od n, detC n Q * h Q ∂haarO n
      map_add' := fun h₁ h₂ => by
        rw [← integral_add (hint h₁) (hint h₂)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add h₁ h₂] with Q hQ
        rw [hQ, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c h] with Q hQ
        rw [hQ, Pi.smul_apply, smul_eq_mul]
        ring }
  have hL : ∀ h : Lp ℂ 1 (haarO n), L h = ∫ Q : Od n, detC n Q * h Q ∂haarO n := fun h => rfl
  set Λ : Lp ℂ 1 (haarO n) →L[ℂ] ℂ := L.mkContinuous 1 (fun h => by
      rw [hL, one_mul, L1.norm_eq_integral_norm]
      calc ‖∫ Q : Od n, detC n Q * h Q ∂haarO n‖ ≤ ∫ Q : Od n, ‖detC n Q * h Q‖ ∂haarO n :=
            norm_integral_le_integral_norm _
        _ = ∫ Q : Od n, ‖h Q‖ ∂haarO n := by
            congr 1
            funext Q
            rw [norm_mul, norm_detC, one_mul]) with hΛ
  have hΛf : ∀ h : Lp ℂ 1 (haarO n), Λ h = ∫ Q : Od n, detC n Q * h Q ∂haarO n := fun h => rfl
  have hle : Ar n (n - 1) ≤ Λ.ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker Λ)
    rw [Submodule.span_le]
    rintro h ⟨Ξ, hΞ, hh⟩
    show Λ h = 0
    rw [hΛf]
    have hrank : Ξ.rank < n := by omega
    rw [← part1 Ξ hrank]
    apply integral_congr_ae
    filter_upwards [hh] with Q hQ
    rw [hQ]
  have := hle hf
  rw [LinearMap.mem_ker] at this
  rw [← hΛf]
  exact this

end FourierRankQLB.Aux34

open FourierRankQLB FourierRankQLB.Aux34 in
/-- Lemma 3.4 (Reflection orthogonality). -/
theorem solution {n : ℕ} (hn : 1 ≤ n) :
    (∀ Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ.rank < n →
      ∫ Q : Od n, (((Q : Matrix (Fin n) (Fin n) ℝ).det : ℝ) : ℂ) * chi Ξ Q ∂haarO n = 0) ∧
    (∀ f ∈ Vr n (n - 1),
      ∫ Q : Od n, (((Q : Matrix (Fin n) (Fin n) ℝ).det : ℝ) : ℂ) * f Q ∂haarO n = 0) ∧
    (∀ f ∈ Ar n (n - 1),
      ∫ Q : Od n, (((Q : Matrix (Fin n) (Fin n) ℝ).det : ℝ) : ℂ) * f Q ∂haarO n = 0) :=
  ⟨fun Ξ hΞ => part1 Ξ hΞ, fun f hf => part2 hn f hf, fun f hf => part3 hn f hf⟩
