-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4InverseCashChangeVariables
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:12:02.249314+00:00
-- url     : https://prove2.me/submissions/33356a7a-45da-4bf3-80f4-322a90a25649

import Theorems.hex_34.hex_3f.Thm_Renaud2019_Parisian_Bridges_m4PaymentInverseStieltjes
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative dividend-weight integral is the integral over paid
cash levels of the weight at the corresponding payment clock. -/
theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A)
    (hAc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (μ : Measure ℝ) (hμ0 : μ (Iio (0:ℝ)) = 0)
    (hμC : ∀ t : ℝ≥0, μ (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (A t))
    (W : ℝ≥0 → ℝ≥0∞) (hW : Measurable W) :
    let T (y : ℝ) := ⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)
    (∫⁻ t, W t.toNNReal ∂μ) =
      ∫⁻ y in Ioi (0:ℝ), if T y < ⊤ then W (T y).toNNReal else 0 := by
  let T (y : ℝ) := ⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)
  let B : Set ℝ := {y | 0 < y ∧ T y < ⊤}
  have hm : Measurable T := (show Monotone T from fun y z hyz =>
    le_iInf fun t => le_iInf fun hz => iInf_le_of_le t (iInf_le_of_le (hyz.trans_lt hz) le_rfl)).measurable
  have he : μ = (volume.restrict B).map (fun y => (T y).toReal) :=
    Renaud2019.Parisian.Bridges.m4PaymentInverseStieltjes A hA hAc μ hμ0 hμC
  have hF : Measurable (fun t : ℝ => W t.toNNReal) := hW.comp measurable_real_toNNReal
  change _ = ∫⁻ y in Ioi (0:ℝ), if T y < ⊤ then W (T y).toNNReal else 0
  rw [he,lintegral_map hF hm.ennreal_toReal]
  simp only [ENNReal.toNNReal_toReal_eq]
  have hK : MeasurableSet {y | T y < ⊤} := measurableSet_lt hm measurable_const
  have hKB : {y | T y < ⊤} ∩ Ioi (0:ℝ) = B := by ext y; exact and_comm
  calc
    (∫⁻ y in B, W (T y).toNNReal) =
      ∫⁻ y in Ioi (0:ℝ), {y | T y < ⊤}.indicator (fun z => W (T z).toNNReal) y := by
        rw [lintegral_indicator hK, Measure.restrict_restrict hK,hKB]
    _ = _ := by
      apply lintegral_congr
      intro y
      change {z | T z < ⊤}.indicator (fun z => W (T z).toNNReal) y =
        (if T y < ⊤ then W (T y).toNNReal else 0)
      by_cases h : T y < ⊤
      · rw [indicator_of_mem (show y ∈ {z | T z < ⊤} from h),if_pos h]
      · rw [indicator_of_notMem (show y ∉ {z | T z < ⊤} from h),if_neg h]
