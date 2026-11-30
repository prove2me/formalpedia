-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_mul_log_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:46.537062+00:00
-- url     : https://prove2.me/submissions/2db3870a-cab5-4ac8-a80b-35f80b4f21b7

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_31.hex_4f.Thm_SubAddEnt_map_select_coords_prod_pi
import Theorems.hex_15.hex_c6.Thm_SubAddEnt_condExpFirstK_nonneg_ae
import Theorems.hex_37.hex_a4.Thm_SubAddEnt_condExpFirstK_integrable
import Theorems.hex_15.hex_d1.Thm_SubAddEnt_condExpFirstK_measurable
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
    Integrable (fun x => condExpFirstK (μs := μs) k f x *
                         log (condExpFirstK (μs := μs) k f x)) μˢ := by
  -- Define T = condExpFirstK k f for readability
  set T := condExpFirstK (μs := μs) k f
  -- Define h = condExpFirstK k (f * log f)
  set h := condExpFirstK (μs := μs) k (fun z => f z * log (f z))

  -- T is nonnegative a.e.
  have hT_nn : 0 ≤ᵐ[μˢ] T := condExpFirstK_nonneg_ae k f hf_nn

  -- h is integrable (by condExpFirstK_integrable)
  have hh_int : Integrable h μˢ := condExpFirstK_integrable k (fun z => f z * log (f z)) hf_log_int

  -- T is measurable
  have hT_meas : Measurable T := condExpFirstK_measurable k f hf_meas

  -- By Jensen's inequality: T * log T ≤ h a.e.
  -- This follows from the convexity of t * log t
  have h_jensen : ∀ᵐ x ∂μˢ, T x * log (T x) ≤ h x := by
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
    -- f ∘ φ satisfies the nonnegativity condition a.e.
    have hfφ_nn : 0 ≤ᵐ[μˢ.prod μˢ] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn
    have hfφ_ae_ae : ∀ᵐ x ∂μˢ, ∀ᵐ y ∂μˢ, 0 ≤ f (φ (x, y)) := Measure.ae_ae_of_ae_prod hfφ_nn
    -- f ∘ φ is integrable
    have hfφ_int : Integrable (f ∘ φ) (μˢ.prod μˢ) := hφ_mp.integrable_comp_of_integrable hf_int
    have hint_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (φ (x, y))) μˢ := hfφ_int.prod_right_ae
    -- f * log f ∘ φ is integrable
    have hflogφ_int : Integrable ((fun z => f z * log (f z)) ∘ φ) (μˢ.prod μˢ) :=
      hφ_mp.integrable_comp_of_integrable hf_log_int
    have hlogint_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (φ (x, y)) * log (f (φ (x, y)))) μˢ :=
      hflogφ_int.prod_right_ae
    -- Apply Jensen's inequality slicewise
    filter_upwards [hfφ_ae_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    -- At this point, we need Jensen for the conditional expectation
    have hφ_convex : ConvexOn ℝ (Ici 0) (fun t => t * log t) := Real.convexOn_mul_log
    have hcont : ContinuousOn (fun t => t * log t) (Ici 0) := Real.continuous_mul_log.continuousOn
    have hclosed : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
    -- The slice function
    set g := fun y => f (φ (x, y))
    have hmem : ∀ᵐ y ∂μˢ, g y ∈ Ici (0 : ℝ) := hnn
    -- T x = ∫ g dμˢ
    have hT_eq : T x = ∫ y, g y ∂μˢ := by
      simp only [T, condExpFirstK, hφ_def, g]
    -- h x = ∫ g * log g dμˢ
    have hh_eq : h x = ∫ y, g y * log (g y) ∂μˢ := by
      simp only [h, condExpFirstK, hφ_def, g]
    rw [hT_eq, hh_eq]
    exact hφ_convex.map_integral_le hcont hclosed hmem hint hlogint

  -- The bounding function: |h| + 1
  have hbound_int : Integrable (fun x => |h x| + 1) μˢ := hh_int.abs.add (integrable_const 1)

  -- T * log T is AEStronglyMeasurable
  have hTlog_aesm : AEStronglyMeasurable (fun x => T x * log (T x)) μˢ :=
    (hT_meas.mul (measurable_log.comp hT_meas)).aestronglyMeasurable

  apply Integrable.mono' hbound_int hTlog_aesm
  -- The bound: ‖T * log T‖ ≤ |h| + 1
  filter_upwards [hT_nn, h_jensen] with x hT_x_nn hj_x
  rw [Real.norm_eq_abs]
  -- Need: |T x * log (T x)| ≤ |h x| + 1
  by_cases hTx_le_one : T x ≤ 1
  · -- Case: T x ≤ 1
    by_cases hTx_pos : 0 < T x
    · -- 0 < T x ≤ 1: use |x log x| < 1
      have hbound : |T x * log (T x)| < 1 := by
        rw [mul_comm]
        exact Real.abs_log_mul_self_lt (T x) hTx_pos hTx_le_one
      linarith [abs_nonneg (h x)]
    · -- T x = 0 (since T x ≥ 0 and ¬(0 < T x))
      push Not at hTx_pos
      have hTx_zero : T x = 0 := le_antisymm hTx_pos hT_x_nn
      simp only [hTx_zero, zero_mul, abs_zero]
      linarith [abs_nonneg (h x)]
  · -- Case: T x > 1: T * log T ≥ 0 and T * log T ≤ h, so |T * log T| ≤ |h|
    push Not at hTx_le_one
    have hTlog_nn : 0 ≤ T x * log (T x) := Real.mul_log_nonneg (le_of_lt hTx_le_one)
    have : |T x * log (T x)| = T x * log (T x) := abs_of_nonneg hTlog_nn
    rw [this]
    calc T x * log (T x) ≤ h x := hj_x
      _ ≤ |h x| := le_abs_self _
      _ ≤ |h x| + 1 := by linarith
end SubAddEnt
