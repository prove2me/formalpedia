-- Prove2me | solution 1 for LeastSquares.gaussian_complexity_ratio_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:48.050822+00:00
-- url     : https://prove2.me/submissions/8fcdf74d-c451-48a3-9dca-5b79ddc7af33

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_9d.hex_5a.Thm_LeastSquares_smul_mem_localizedBall_of_starShaped
import Theorems.hex_8e.hex_db.Thm_LeastSquares_zero_mem_localizedBall_of_starShaped
import Theorems.hex_c5.hex_ef.Thm_LeastSquares_localGaussianComplexity_integrand_integrable
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H) (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by
  unfold LocalGaussianComplexity
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hα : 0 < δ / t := div_pos hδ ht
  have htδ : 0 < t / δ := div_pos ht hδ
  have htδ_nonneg : 0 ≤ t / δ := le_of_lt htδ
  have h0_mem_t : (0 : X → ℝ) ∈ localizedBall H t x :=
    zero_mem_localizedBall_of_starShaped n H t (le_of_lt ht) x hH
  have h0_mem_δ : (0 : X → ℝ) ∈ localizedBall H δ x :=
    zero_mem_localizedBall_of_starShaped n H δ (le_of_lt hδ) x hH
  have hne_t : (localizedBall H t x).Nonempty := ⟨0, h0_mem_t⟩
  have hne_δ : (localizedBall H δ x).Nonempty := ⟨0, h0_mem_δ⟩
  set Z := fun (w : Fin n → ℝ) (g : X → ℝ) => |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| with hZ_def
  have h_pointwise : ∀ w : Fin n → ℝ,
      ⨆ h ∈ localizedBall H t x, Z w h ≤ (t / δ) * ⨆ g ∈ localizedBall H δ x, Z w g := by
    intro w
    have h_rhs_nonneg : 0 ≤ (t / δ) * ⨆ g ∈ localizedBall H δ x, Z w g := by
      apply mul_nonneg htδ_nonneg
      apply Real.iSup_nonneg; intro g; apply Real.iSup_nonneg; intro _; exact abs_nonneg _
    apply Real.iSup_le _ h_rhs_nonneg; intro h
    apply Real.iSup_le _ h_rhs_nonneg; intro hh
    have h_scaled_mem : ((δ / t) • h) ∈ localizedBall H δ x :=
      smul_mem_localizedBall_of_starShaped n H δ t hδ ht hδt x hH h hh
    have h_Z_scale : Z w ((δ / t) • h) = (δ / t) * Z w h := by
      simp only [hZ_def, Pi.smul_apply, smul_eq_mul]
      have h_sum_eq : ∑ i : Fin n, w i * (δ / t * h (x i)) = (δ / t) * ∑ i, w i * h (x i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h_sum_eq, ← mul_assoc, abs_mul, abs_mul, abs_of_pos hα, abs_mul]; ring
    have h_abs_scale : Z w h = (t / δ) * Z w ((δ / t) • h) := by
      rw [h_Z_scale]
      have h_td : t / δ * (δ / t) = 1 := by field_simp
      symm; calc t / δ * (δ / t * Z w h) = (t / δ * (δ / t)) * Z w h := by ring
        _ = 1 * Z w h := by rw [h_td]
        _ = Z w h := by ring
    rw [h_abs_scale]
    apply mul_le_mul_of_nonneg_left _ htδ_nonneg
    have hbdd : BddAbove (Set.range fun g => ⨆ (_ : g ∈ localizedBall H δ x), Z w g) := by
      use δ * empiricalNorm n (fun i => w i) + 1
      intro y hy
      obtain ⟨g, rfl⟩ := hy
      by_cases hg : g ∈ localizedBall H δ x
      · simp only [ciSup_pos hg]
        trans (δ * empiricalNorm n (fun i => w i))
        · -- Cauchy-Schwarz bound
          simp only [hZ_def]
          by_cases hn : n = 0
          · subst hn
            simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
            apply mul_nonneg (le_of_lt hδ) (empiricalNorm_nonneg 0 _)
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_nonneg : (0 : ℝ) ≤ n := le_of_lt hn_pos
          have hinv_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_nonneg
          have hCS_upper := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => w i) (fun i => g (x i))
          have hCS_neg : ∑ i : Fin n, (-(w i)) * g (x i) ≤ √(∑ i : Fin n, (-(w i)) ^ 2) * √(∑ i : Fin n, g (x i) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -(w i)) (fun i => g (x i))
          have hCS_neg' : -(∑ i : Fin n, w i * g (x i)) ≤ √(∑ i : Fin n, w i ^ 2) * √(∑ i : Fin n, g (x i) ^ 2) := by
            have h1 : ∑ i : Fin n, (-(w i)) * g (x i) = -(∑ i : Fin n, w i * g (x i)) := by
              simp only [neg_mul, Finset.sum_neg_distrib]
            have h2 : ∑ i : Fin n, (-(w i)) ^ 2 = ∑ i : Fin n, w i ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _; ring
            rw [h1, h2] at hCS_neg
            exact hCS_neg
          have hCS : |∑ i : Fin n, w i * g (x i)| ≤ √(∑ i : Fin n, w i ^ 2) * √(∑ i : Fin n, g (x i) ^ 2) := by
            rw [abs_le]
            constructor
            · linarith [mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, w i ^ 2)) (Real.sqrt_nonneg (∑ i : Fin n, g (x i) ^ 2))]
            · exact hCS_upper
          calc |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * g (x i)|
              = (n : ℝ)⁻¹ * |∑ i : Fin n, w i * g (x i)| := by
                rw [abs_mul, abs_of_nonneg hinv_nonneg]
            _ ≤ (n : ℝ)⁻¹ * (√(∑ i : Fin n, w i ^ 2) * √(∑ i : Fin n, g (x i) ^ 2)) := by
                apply mul_le_mul_of_nonneg_left hCS hinv_nonneg
            _ = (n : ℝ)⁻¹ * (√n * empiricalNorm n (fun i => w i)) *
                  (√n * empiricalNorm n (fun i => g (x i))) := by
                have heq : ∀ f : Fin n → ℝ, √(∑ i : Fin n, f i ^ 2) = √n * empiricalNorm n f := by
                  intro f
                  unfold empiricalNorm
                  symm
                  calc √n * √((n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2)
                      = √n * (√((n : ℝ)⁻¹) * √(∑ i : Fin n, f i ^ 2)) := by
                        rw [Real.sqrt_mul (inv_nonneg.mpr hn_nonneg)]
                    _ = √n * ((√n)⁻¹ * √(∑ i : Fin n, f i ^ 2)) := by
                        rw [Real.sqrt_inv (n : ℝ)]
                    _ = (√n * (√n)⁻¹) * √(∑ i : Fin n, f i ^ 2) := by ring
                    _ = 1 * √(∑ i : Fin n, f i ^ 2) := by
                        rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos)]
                    _ = √(∑ i : Fin n, f i ^ 2) := by ring
                rw [heq, heq]
                ring
            _ = empiricalNorm n (fun i => w i) * empiricalNorm n (fun i => g (x i)) := by
                have hsqrt_cancel : (n : ℝ)⁻¹ * √n * √n = 1 := by
                  rw [mul_assoc, Real.mul_self_sqrt hn_nonneg]
                  exact inv_mul_cancel₀ (ne_of_gt hn_pos)
                calc (n : ℝ)⁻¹ * (√n * empiricalNorm n (fun i => w i)) *
                      (√n * empiricalNorm n (fun i => g (x i)))
                    = (n : ℝ)⁻¹ * √n * √n * empiricalNorm n (fun i => w i) *
                        empiricalNorm n (fun i => g (x i)) := by ring
                  _ = 1 * empiricalNorm n (fun i => w i) * empiricalNorm n (fun i => g (x i)) := by
                      rw [hsqrt_cancel]
                  _ = empiricalNorm n (fun i => w i) * empiricalNorm n (fun i => g (x i)) := by
                      ring
            _ ≤ empiricalNorm n (fun i => w i) * δ := by
                apply mul_le_mul_of_nonneg_left hg.2 (empiricalNorm_nonneg n _)
            _ = δ * empiricalNorm n (fun i => w i) := by ring
        · linarith
      · simp only [ciSup_neg hg]
        rw [Real.sSup_empty]
        apply add_nonneg
        · apply mul_nonneg (le_of_lt hδ) (empiricalNorm_nonneg _ _)
        · linarith
    apply le_ciSup_of_le hbdd ((δ / t) • h)
    simp only [ciSup_pos h_scaled_mem]
    exact le_refl _
  rw [div_le_div_iff₀ ht hδ]
  have hZ_eq_t : ∀ w, (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) =
      ⨆ h ∈ localizedBall H t x, Z w h := by intro w; rfl
  have hZ_eq_δ : ∀ w, (⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) =
      ⨆ g ∈ localizedBall H δ x, Z w g := by intro w; rfl
  simp only [hZ_eq_t, hZ_eq_δ]
  calc (∫ w, ⨆ h ∈ localizedBall H t x, Z w h ∂stdGaussianPi n) * δ
      ≤ (∫ w, (t / δ) * ⨆ g ∈ localizedBall H δ x, Z w g ∂stdGaussianPi n) * δ := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ)
        apply integral_mono_of_nonneg
        · apply ae_of_all; intro w; exact Real.iSup_nonneg (fun _ => Real.iSup_nonneg (fun _ => abs_nonneg _))
        · apply Integrable.const_mul
          exact localGaussianComplexity_integrand_integrable n H δ hδ x
        · exact ae_of_all _ h_pointwise
    _ = (t / δ) * (∫ w, ⨆ g ∈ localizedBall H δ x, Z w g ∂stdGaussianPi n) * δ := by
        rw [← integral_const_mul]
    _ = (∫ w, ⨆ g ∈ localizedBall H δ x, Z w g ∂stdGaussianPi n) * t := by
        field_simp
end LeastSquares
