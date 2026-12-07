-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:57:25.44273+00:00
-- url     : https://prove2.me/submissions/6ef06a86-e857-44df-bc01-eb4c274f452c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fb.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_original_forward_lamperti_complete
import Theorems.hex_a5.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
        (Measurable kill → StageDPathwise.theorem10_2_forward_pathwise X kill T) ∧
          StageDPathwise.theorem10_2_reverse_extended T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro X kill T
  exact ⟨fun h => Kyprianou.Ch10.LampertiRepair.original_forward_lamperti_complete X kill T h, Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete T⟩
