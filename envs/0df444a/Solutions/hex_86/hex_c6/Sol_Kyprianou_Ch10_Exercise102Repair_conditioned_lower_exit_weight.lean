-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.conditioned_lower_exit_weight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:48:09.146691+00:00
-- url     : https://prove2.me/submissions/c118075b-53d0-48f8-93af-bac088d635d1

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_94.hex_92.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_lower_contact_no_negative_jump
import Theorems.hex_5a.hex_ec.Thm_Kyprianou_Ch10_Bridges_clean_state_at_observation

open MeasureTheory Set Filter
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow IsLevyConditioning)
open scoped NNReal ENNReal Function Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (y : ℝ) (hy0 : 0 ≤ y) (hyx : y < (x : ℝ)) (w : Ω)
    (hStart : X.path 0 w = (x : ℝ)) (hFin : firstBelow X y w ≠ ⊤) :
    levyDensity X x (firstBelow X y w).toNNReal w = ENNReal.ofReal (y/(x : ℝ)) := by
  classical
  let L := firstBelow X y w
  let r := L.toNNReal
  have hr : (r : Mass) = L := ENNReal.coe_toNNReal hFin
  have hB : X.path r w = y := Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_contact_no_negative_jump
    (fun t => X.path t w) (fun t => X.leftLimit t w) (hX.1 w)
    (X.left_limit_correct w) (X.no_negative_jump w) y (by rwa [hStart]) hFin
  have hr0 : 0 < r := by
    by_contra! h
    have e : r = 0 := le_antisymm h bot_le
    exact hyx.ne (by simpa only [e,hStart] using hB.symm)
  have hc : (∀ s : Time, s < r → 0 ≤ X.path s w) ∧ 0 ≤ X.path r w := by
    refine ⟨?_,by rwa [hB]⟩
    intro t ht
    by_cases hz : t = 0
    · simpa only [hz,hStart] using x.coe_nonneg
    · by_contra! h
      have hh : L ≤ (t : Mass) := sInf_le
        ⟨ENNReal.coe_ne_top, ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz),by simpa using h.trans_le hy0⟩
      exact ht.not_ge (ENNReal.coe_le_coe.mp (hr ▸ hh))
  have hcL := Kyprianou.Ch10.Bridges.clean_state_at_observation X hX r hr0 w
  by_cases h : (r : Mass) < Levy.firstStrictNegative X.path w
  · simp [r,levyDensity] at hB h ⊢
    rw [if_pos h,hB]
  · have hh : Real.toNNReal (X.path r w) = 0 := by
      simpa only [if_pos hc,if_neg h] using hcL
    have hy : y = 0 := by
      have he := congrArg (fun z : Time => (z : ℝ)) hh
      simpa only [hB,Real.coe_toNNReal _ hy0,NNReal.coe_zero] using he
    change (if (r : Mass) < Levy.firstStrictNegative X.path w then _ else 0) = _
    simp [h,hy]
