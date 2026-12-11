-- Prove2me | solution 1 for Mata2024.Bridges.mixedCostPayoffData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:54.557123+00:00
-- url     : https://prove2.me/submissions/de1e70a4-2389-443b-be9e-9a5039ee91c3

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_28.hex_59.Thm_Mata2024_Bridges_leftSlopeFromLeft
import Theorems.hex_9f.hex_18.Thm_Mata2024_Bridges_clippedPayoffSlopeEndpoints
import Theorems.hex_f7.hex_2b.Thm_Mata2024_Bridges_clippedPayoffCostMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (p : ℝ) (hp : p∈Icc 0 1) :
    let l (y : ℝ) := β*α-r*mixedSlope w p y
    Monotone l ∧ Measurable l ∧ (∀ y, ‖l y‖ ≤ β*α) := by
  dsimp only
  let L (s y : ℝ) := β*α-r*mixedSlope w s y
  have hL := Mata2024.Bridges.leftSlopeFromLeft w (β*α/r) hw.1 hw.2.2.1 hw.2.2.2.1
  obtain ⟨hm0,hm1,hB0,hB1,hAff,_,_⟩ :=
    Mata2024.Bridges.clippedPayoffSlopeEndpoints α r β hr w hw hL
  obtain ⟨ha0,ha1⟩ := Mata2024.Bridges.clippedPayoffCostMonotone α r β hr w hw hL
  have ha : Monotone (L p) := by
    intro x y hxy
    simp_rw [show L p = _ from funext (hAff p)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha0 hxy) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ha1 hxy) hp.1)
  refine ⟨ha,ha.measurable,?_⟩
  intro y
  change ‖L p y‖ ≤ _
  rw [show L p y = _ from hAff p y]
  calc
    ‖(1-p)*L 0 y+p*L 1 y‖ ≤ ‖(1-p)*L 0 y‖+‖p*L 1 y‖ := norm_add_le _ _
    _ = (1-p)*‖L 0 y‖+p*‖L 1 y‖ := by
      rw [norm_mul,norm_mul,Real.norm_eq_abs (1-p),Real.norm_eq_abs p,
        abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg hp.1]
    _ ≤ (1-p)*(β*α)+p*(β*α) := add_le_add
      (mul_le_mul_of_nonneg_left (hB0 y) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hB1 y) hp.1)
    _ = β*α := by ring
