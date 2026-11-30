-- Prove2me | solution 1 for GlobalTheory.Mem.GJModel.sit_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:13:20.906157+00:00
-- url     : https://prove2.me/submissions/33261411-13af-4f00-9c5a-e9d058782f3c

import Mathlib
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_88.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstMapInjective
import Definitions.hex_68.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsAllLifts
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GJModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.GJModel
theorem _root_.solution {B : Base} {C : Cols B} (G : GJStage B C) (i : G.jet.Sit) :
    Nonempty ((C.mem (G.jetU i)).C.cls (G.jet.jOf i - 1)) ∧ Nonempty ((C.mem (G.jetU i)).C.cls (G.jet.jOf i)) ∧
      5 ≤ B.places.resChar (G.jetW i) ∧
      (B.host.cls (B.places.resChar (G.jetW i)) = .signal ∨ B.host.cls (B.places.resChar (G.jetW i)) = .inertClass) := by
  refine ⟨⟨G.jetL i⟩, ⟨G.jetL' i⟩, ?_, ?_⟩
  · rw [G.jetW_l]; exact (G.jet.loc i).five_le_l
  · rw [G.jetW_l]; exact G.jet.l_inert i
end GlobalTheory.Mem.GJModel
