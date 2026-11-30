-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_mul_log_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:48.372807+00:00
-- url     : https://prove2.me/submissions/d340563c-9153-49af-b934-3039437e0fa6

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_6f.hex_7a.Thm_SubAddEnt_condExpExceptCoord_mul_log_ge_at
import Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable
import Theorems.hex_c8.hex_42.Thm_SubAddEnt_integrable_update_slice
import Theorems.hex_a9.hex_81.Thm_SubAddEnt_ae_nonneg_slice_of_ae_nonneg
import Theorems.hex_69.hex_58.Thm_SubAddEnt_condExpExceptCoord_nonneg_ae
import Theorems.hex_eb.hex_e0.Thm_condExpExceptCoord_stronglyMeasurable


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                         log (condExpExceptCoord (μs := μs) i f x)) μˢ := by
  -- Define g = condExpExceptCoord i f for readability
  set g := condExpExceptCoord (μs := μs) i f
  -- Define h = condExpExceptCoord i (f * log f)
  set h := condExpExceptCoord (μs := μs) i (fun z => f z * log (f z))

  -- g is nonnegative a.e.
  have hg_nn : 0 ≤ᵐ[μˢ] g := condExpExceptCoord_nonneg_ae i f hf_nn

  -- h is integrable (by condExpExceptCoord_integrable)
  have hh_int : Integrable h μˢ := condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int

  -- g is strongly measurable
  have hg_sm : StronglyMeasurable g :=
    condExpExceptCoord_stronglyMeasurable i f (hf_meas.stronglyMeasurable)

  -- g is measurable
  have hg_meas : Measurable g := hg_sm.measurable

  -- By Jensen's inequality: g * log g ≤ h a.e.
  have h_jensen : ∀ᵐ x ∂μˢ, g x * log (g x) ≤ h x := by
    have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
    have hint_ae := integrable_update_slice i f hf_int
    have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int
    filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    exact condExpExceptCoord_mul_log_ge_at i f x hnn hint hlogint

  -- The bounding function: |h| + 1
  have hbound_int : Integrable (fun x => |h x| + 1) μˢ := hh_int.abs.add (integrable_const 1)

  -- g * log g is AEStronglyMeasurable
  have hglog_aesm : AEStronglyMeasurable (fun x => g x * log (g x)) μˢ :=
    (hg_meas.mul (measurable_log.comp hg_meas)).aestronglyMeasurable

  apply Integrable.mono' hbound_int hglog_aesm
  -- The bound: ‖g * log g‖ ≤ |h| + 1
  filter_upwards [hg_nn, h_jensen] with x hg_x_nn hj_x
  rw [Real.norm_eq_abs]
  -- Need: |g x * log (g x)| ≤ |h x| + 1
  by_cases hgx_le_one : g x ≤ 1
  · -- Case: g x ≤ 1
    by_cases hgx_pos : 0 < g x
    · -- 0 < g x ≤ 1: use |x log x| < 1
      have hbound : |g x * log (g x)| < 1 := by
        rw [mul_comm]
        exact Real.abs_log_mul_self_lt (g x) hgx_pos hgx_le_one
      linarith [abs_nonneg (h x)]
    · -- g x = 0 (since g x ≥ 0 and ¬(0 < g x))
      push Not at hgx_pos
      have hgx_zero : g x = 0 := le_antisymm hgx_pos hg_x_nn
      simp only [hgx_zero, zero_mul, abs_zero]
      linarith [abs_nonneg (h x)]
  · -- Case: g x > 1: g * log g ≥ 0 and g * log g ≤ h, so |g * log g| ≤ |h|
    push Not at hgx_le_one
    have hglog_nn : 0 ≤ g x * log (g x) := Real.mul_log_nonneg (le_of_lt hgx_le_one)
    have : |g x * log (g x)| = g x * log (g x) := abs_of_nonneg hglog_nn
    rw [this]
    calc g x * log (g x) ≤ h x := hj_x
      _ ≤ |h x| := le_abs_self _
      _ ≤ |h x| + 1 := by linarith
end SubAddEnt
