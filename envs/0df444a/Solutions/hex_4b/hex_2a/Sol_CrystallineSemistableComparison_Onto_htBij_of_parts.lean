-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.htBij_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:41.631492+00:00
-- url     : https://prove2.me/submissions/83b0806f-f79d-4934-bddd-d1b6533dddc6

import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
import Definitions.hex_13.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HtBijOfParts
import Theorems.hex_3e.hex_d4.Thm_CrystallineSemistableComparison_Onto_ontoAll_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open HT
theorem solution (h : Parts) (hR : HodgeTateDimensionEquality) (hH : HodgeTateMapExists) (hS : SqEx3) (hD : DiagEt3) (hF : EtFin) : HTBij := by
  intro l _ K _
  obtain ⟨P, hP⟩ := hH l K
  refine ⟨P, fun M hM => ⟨(hP M hM).1, (hP M hM).2, fun d hd n => ?_⟩⟩
  have hs : Surj P M n := ontoAll_of h hS hD hF l K P (fun N hN => (hP N hN).1) M d hM hd n
  exact ⟨hs, hR l K P M n hM (hF l K M hM n) ((hP M hM).1 n) hs⟩
