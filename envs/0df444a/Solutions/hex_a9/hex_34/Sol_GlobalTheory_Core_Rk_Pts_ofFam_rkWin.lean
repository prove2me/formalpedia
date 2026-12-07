-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.ofFam_rkWin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:45.718263+00:00
-- url     : https://prove2.me/submissions/ec04b0a8-3b5c-47ba-bd59-684e0015328e

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Theorems.hex_b3.hex_5b.Thm_GlobalTheory_Core_Rk_Pts_ofFam_covered
import Theorems.hex_b6.hex_30.Thm_GlobalTheory_Core_Rk_Pts_RKAll_rkWin
import Theorems.hex_ce.hex_37.Thm_GlobalTheory_Core_Rk_Pts_RKRoom_rkWin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
namespace GlobalTheory.Core.Rk
namespace Pts
theorem _root_.solution {ε : ℝ} (F : FamCore ε) (h : (Pts.ofFam F).RKAll) : (Pts.ofFam F).RKWin :=
  h.rkWin (Pts.ofFam_covered F)
end Pts
end GlobalTheory.Core.Rk
