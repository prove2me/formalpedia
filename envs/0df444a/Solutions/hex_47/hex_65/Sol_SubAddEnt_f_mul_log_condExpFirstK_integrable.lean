-- Prove2me | solution 1 for SubAddEnt.f_mul_log_condExpFirstK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:32.943659+00:00
-- url     : https://prove2.me/submissions/8b6a441a-d8c0-4c7b-b99e-7332f32f3583

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_31.hex_4f.Thm_SubAddEnt_map_select_coords_prod_pi
import Theorems.hex_15.hex_c6.Thm_SubAddEnt_condExpFirstK_nonneg_ae
import Theorems.hex_15.hex_d1.Thm_SubAddEnt_condExpFirstK_measurable
import Theorems.hex_95.hex_3f.Thm_SubAddEnt_condExpFirstK_mul_log_integrable
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => f x * log (condExpFirstK (μs := μs) k f x)) μˢ := by
  -- Define T = condExpFirstK k f for readability
  set T := condExpFirstK (μs := μs) k f
  -- T is nonnegative a.e.
  have hT_nn : 0 ≤ᵐ[μˢ] T := condExpFirstK_nonneg_ae k f hf_nn
  -- T is measurable
  have hT_meas : Measurable T := condExpFirstK_measurable k f hf_meas
  -- T * log T is integrable
  have hTlogT_int : Integrable (fun x => T x * log (T x)) μˢ :=
    condExpFirstK_mul_log_integrable k f hf_meas hf_nn hf_int hf_log_int

  -- The substitution map φ : μˢ × μˢ → μˢ that selects coords based on k
  set φ := fun (p : (Fin n → Ω) × (Fin n → Ω)) =>
    (fun j : Fin n => if j.val < k.val then p.1 j else p.2 j) with hφ_def
  -- φ is measurable
  have hφ_meas : Measurable φ := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j.val < k.val
    · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
    · simp only [hφ_def, if_neg h]; exact measurable_snd.eval
  -- φ is measure-preserving
  have hφ_mp : MeasurePreserving φ (μˢ.prod μˢ) μˢ := ⟨hφ_meas, map_select_coords_prod_pi k⟩

  -- Key observation: T(φ(x, y)) = T(x) because T only depends on the first k coordinates
  have hT_first_k : ∀ x y, T (φ (x, y)) = T x := by
    intro x y
    simp only [T, condExpFirstK, hφ_def]
    congr 1 with w
    congr 1 with j
    by_cases hj : j.val < k.val
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]

  -- f ∘ φ is integrable
  have hfφ_int : Integrable (f ∘ φ) (μˢ.prod μˢ) := hφ_mp.integrable_comp_of_integrable hf_int

  -- The product function (x, y) ↦ f(φ(x,y)) * log(T(x)) is integrable
  have hprod_int : Integrable (fun p : (Fin n → Ω) × (Fin n → Ω) => f (φ p) * log (T p.1)) (μˢ.prod μˢ) := by

    -- Use Fubini for integrability
    have hprod_aesm : AEStronglyMeasurable (fun p => f (φ p) * log (T p.1)) (μˢ.prod μˢ) := by
      apply AEStronglyMeasurable.mul
      · exact (hf_meas.comp hφ_meas).aestronglyMeasurable
      · exact (measurable_log.comp (hT_meas.comp measurable_fst)).aestronglyMeasurable

    have hfφ_nn : 0 ≤ᵐ[μˢ.prod μˢ] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn
    have hfφ_ae_ae : ∀ᵐ x ∂μˢ, ∀ᵐ y ∂μˢ, 0 ≤ f (φ (x, y)) := Measure.ae_ae_of_ae_prod hfφ_nn
    have hint_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (φ (x, y))) μˢ := hfφ_int.prod_right_ae

    -- For a.e. x, the inner integral ∫ |f(φ(x,y)) * log(T(x))| dμˢ(y) = |log(T(x))| * T(x)
    have h_inner : ∀ᵐ x ∂μˢ, ∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂μˢ = ‖T x * log (T x)‖ := by
      filter_upwards [hfφ_ae_ae, hint_ae, hT_nn] with x hnn hint hT_x_nn
      have h1 : ∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂μˢ = ∫ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ ∂μˢ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [norm_mul]
      rw [h1]
      have h2 : ∫ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ ∂μˢ = ‖log (T x)‖ * ∫ y, ‖f (φ (x, y))‖ ∂μˢ := by
        have heq : ∀ y, ‖f (φ (x, y))‖ * ‖log (T x)‖ = ‖log (T x)‖ * ‖f (φ (x, y))‖ := fun y => mul_comm _ _
        simp_rw [heq]
        exact integral_const_mul _ _
      rw [h2]
      -- ∫ ‖f(φ(x,y))‖ dμˢ = ∫ f(φ(x,y)) dμˢ = T(x) when f ≥ 0 a.e.
      have h3 : ∫ y, ‖f (φ (x, y))‖ ∂μˢ = ∫ y, f (φ (x, y)) ∂μˢ := by
        apply integral_congr_ae
        filter_upwards [hnn] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy]
      rw [h3]
      -- ∫ f(φ(x,y)) dμˢ = T(x)
      have h4 : ∫ y, f (φ (x, y)) ∂μˢ = T x := by
        simp only [T, condExpFirstK, hφ_def]
      rw [h4]
      -- |log(T x)| * T x = |T x * log(T x)| when T x ≥ 0
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hTx_zero : T x = 0
      · simp [hTx_zero]
      · have hTx_pos : 0 < T x := lt_of_le_of_ne hT_x_nn (Ne.symm hTx_zero)
        rw [abs_mul, abs_of_nonneg (le_of_lt hTx_pos), mul_comm]

    -- Now use Fubini: if iterated integral is finite, then the product is integrable
    rw [Integrable, and_iff_right hprod_aesm]
    calc ∫⁻ p, ‖f (φ p) * log (T p.1)‖₊ ∂(μˢ.prod μˢ)
        = ∫⁻ x, ∫⁻ y, ‖f (φ (x, y)) * log (T x)‖₊ ∂μˢ ∂μˢ := by
            rw [MeasureTheory.lintegral_prod _ hprod_aesm.aemeasurable.nnnorm.coe_nnreal_ennreal]
      _ = ∫⁻ x, ENNReal.ofReal (∫ y, ‖f (φ (x, y)) * log (T x)‖ ∂μˢ) ∂μˢ := by
            apply lintegral_congr_ae
            filter_upwards [hint_ae] with x hint
            -- Convert nnnorm to ofReal norm
            have hnorm_eq : ∀ y, (‖f (φ (x, y)) * log (T x)‖₊ : ℝ≥0∞) =
                ENNReal.ofReal ‖f (φ (x, y)) * log (T x)‖ := fun y => by
              rw [← enorm_eq_nnnorm, ← ofReal_norm]
            simp_rw [hnorm_eq]
            rw [ofReal_integral_eq_lintegral_ofReal]
            · -- Integrability of the norm function
              have heq : (fun y => ‖f (φ (x, y)) * log (T x)‖) = (fun y => ‖f (φ (x, y))‖ * ‖log (T x)‖) := by
                ext y; exact norm_mul _ _
              rw [heq]
              exact hint.norm.mul_const _
            · filter_upwards with y; exact norm_nonneg _
      _ = ∫⁻ x, ENNReal.ofReal ‖T x * log (T x)‖ ∂μˢ := by
            apply lintegral_congr_ae
            filter_upwards [h_inner] with x hx
            rw [hx]
      _ = ∫⁻ x, ‖T x * log (T x)‖₊ ∂μˢ := by
            apply lintegral_congr_ae
            filter_upwards with x
            rw [ofReal_norm, enorm_eq_nnnorm]
      _ < ⊤ := hTlogT_int.2

  -- Show that the function is dominated by something integrable
  have hflogT_aesm : AEStronglyMeasurable (fun x => f x * log (T x)) μˢ :=
    (hf_meas.mul (measurable_log.comp hT_meas)).aestronglyMeasurable

  -- Use Fubini characterization: the integral ∫ |f * log T| dμˢ = ∫ |T * log T| dμˢ
  rw [Integrable, and_iff_right hflogT_aesm]

  -- Show ∫⁻ |f * log T| dμˢ = ∫⁻ |T * log T| dμˢ via measure-preserving map
  -- Key: T(φ(p)) = T(p.1) by hT_first_k, so f(φ(p)) * log(T(φ(p))) = f(φ(p)) * log(T(p.1))
  have h_eq_integrand : ∀ p : (Fin n → Ω) × (Fin n → Ω),
      ‖f (φ p) * log (T (φ p))‖₊ = ‖f (φ p) * log (T p.1)‖₊ := by
    intro p
    rw [hT_first_k p.1 p.2]
  calc ∫⁻ x, ‖f x * log (T x)‖₊ ∂μˢ
      = ∫⁻ p, ‖f (φ p) * log (T (φ p))‖₊ ∂(μˢ.prod μˢ) := by
          rw [← hφ_mp.lintegral_comp]
          exact (hf_meas.mul (measurable_log.comp hT_meas)).nnnorm.coe_nnreal_ennreal
    _ = ∫⁻ p, ‖f (φ p) * log (T p.1)‖₊ ∂(μˢ.prod μˢ) := by
          apply lintegral_congr
          intro p
          rw [h_eq_integrand p]
    _ < ⊤ := hprod_int.2
end SubAddEnt
