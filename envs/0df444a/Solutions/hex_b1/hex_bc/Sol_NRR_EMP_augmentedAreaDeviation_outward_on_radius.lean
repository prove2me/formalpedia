-- Prove2me | solution 1 for NRR.EMP.augmentedAreaDeviation_outward_on_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:45.590452+00:00
-- url     : https://prove2.me/submissions/5dbed796-dfe2-4691-a399-3e88697058ce

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
import Theorems.hex_72.hex_51.Thm_NRR_EMP_weightCoercivityGauge_smul
import Theorems.hex_63.hex_87.Thm_NRR_EMP_augmentedPairing_pos_of_gauge_large
import Theorems.hex_86.hex_ee.Thm_NRR_EMP_equalAreaOutwardRadius_pos
import Theorems.hex_58.hex_5d.Thm_NRR_ConvexSubbody_area_nonneg
import Theorems.hex_4a.hex_a6.Thm_NRR_EMP_powerGapBound_nonneg
import Theorems.hex_af.hex_28.Thm_NRR_Geometry_ConvexBody_area_nonneg


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
open Geometry RealInnerProductSpace
variable {n : Nat}
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (x : WeightE' n) (hx : ‖x‖ = 1) :
    0 < inner Real x
      (augmentedAreaDeviation K s hn hs
        (equalAreaOutwardRadius K s hn • x)) := by
  have h_gauge : weightCoercivityGauge (fun i => (equalAreaOutwardRadius K s hn • x) i) > (n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) := by
    have h_gauge_eq : weightCoercivityGauge (fun i => (equalAreaOutwardRadius K s hn • x) i) = (equalAreaOutwardRadius K s hn) * weightCoercivityGauge (fun i => x i) := by
      have h1 : (fun i => (equalAreaOutwardRadius K s hn • x) i) = (equalAreaOutwardRadius K s hn) • (fun i => x i) := rfl
      rw [h1]
      exact weightCoercivityGauge_smul hn (equalAreaOutwardRadius_pos K s hn |> le_of_lt) (fun i => x i)
    have hspec := Classical.choose_spec (exists_positive_gauge_lower_bound_on_sphere hn)
    have hx_lb := hspec.2 x hx
    rw [h_gauge_eq]
    unfold equalAreaOutwardRadius
    have hpos_min := hspec.1
    have hT_nonneg : 0 ≤ (n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) :=
      add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (powerGapBound_nonneg K s) zero_le_one))
        (add_nonneg (mul_nonneg (powerGapBound_nonneg K s) K.area_nonneg) zero_le_one)
    have hG_ge : ((n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) + 1) / Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn) * Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn)
        ≤ ((n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) + 1) / Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn) * weightCoercivityGauge (fun i => x i) :=
      mul_le_mul_of_nonneg_left hx_lb (div_nonneg (by linarith) (le_of_lt hpos_min))
    have h_cancel : ((n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) + 1) / Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn) * Classical.choose (exists_positive_gauge_lower_bound_on_sphere hn)
        = (n : ℝ) * (powerGapBound K s + 1) + (powerGapBound K s * K.area + 1) + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hpos_min)
    linarith
  have hpos := NRR.EMP.augmentedPairing_pos_of_gauge_large K s hn hs (equalAreaOutwardRadius K s hn • x) h_gauge
  rw [inner_smul_left] at hpos
  exact (mul_pos_iff_of_pos_left (equalAreaOutwardRadius_pos K s hn)).mp hpos
end NRR.EMP
