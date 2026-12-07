-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:01:52.904182+00:00
-- url     : https://prove2.me/submissions/96f6ab2e-061f-4560-bd66-33c6f6218b99

import Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∀ T : Mechanism.Parameters, StageDPathwise.theorem10_2_reverse_extended T := by
  intro T
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y hB hM hR hID
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable T Ω m Y hB hM hR hID
  letI : MeasurableSpace D := mD
  obtain ⟨pr,X,ζ,hpr,_,hX,hInd,hK,hE,hLaw,hPath⟩ := hD
  exact ⟨D,mD,pr,X,ζ,hpr,hX,hInd,hK,hE,hLaw,hPath⟩
