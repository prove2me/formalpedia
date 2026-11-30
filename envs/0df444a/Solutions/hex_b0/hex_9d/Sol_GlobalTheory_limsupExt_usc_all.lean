-- Prove2me | solution 1 for GlobalTheory.limsupExt_usc_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:26.863259+00:00
-- url     : https://prove2.me/submissions/ebb5c8e6-35d2-4435-9abd-d0a92de50b0f

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ac.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperSemicontinuousLimsupExt
import Theorems.hex_d6.hex_23.Thm_GlobalTheory_limsupExt_upperSemicontinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (Y : Type) [TopologicalSpace Y] (S : Set Y) (u : Y → ℝ),
    UpperSemicontinuous (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u) :=
  fun Y _ S u => limsupExt_upperSemicontinuous Y S u
end GlobalTheory
