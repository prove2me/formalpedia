-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cotMap_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:18.398275+00:00
-- url     : https://prove2.me/submissions/8bcc00bb-e478-4f11-9909-6c110e2c4291

import Mathlib
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Definitions.hex_a3.hex_94.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsDerGen
import Theorems.hex_cd.hex_02.Thm_PositivityTheory_Xgn_TestGroupPoint_cotMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {R T : Type} [CommRing R] [CommGroup T] (A : Subalgebra R (T → R)) (a : augIdeal A) :
    cotMap A a.1 = (augIdeal A).toCotangent a := by
  have ha1 : a.1.1 1 = 0 := a.2
  exact cotMap_apply _ _ a (by rw [ha1, map_zero, sub_zero])
end PositivityTheory.Xgn.TestGroupPoint
