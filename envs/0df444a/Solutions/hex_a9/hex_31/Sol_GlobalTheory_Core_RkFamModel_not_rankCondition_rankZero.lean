-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.not_rankCondition_rankZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:08.304811+00:00
-- url     : https://prove2.me/submissions/c19efc13-2d97-47e3-ad24-3cb5a0ce7bd6

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_92.hex_82.Thm_GlobalTheory_Core_RkFamModel_recd_dU
import Theorems.hex_6e.hex_47.Thm_GlobalTheory_Core_RkFamModel_columnRank_eq_zero_of_rankZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution (t c N u) : ¬ RK (recd t c N 0) u := by
  show ¬ dU _ u < 2 * _
  rw [recd_dU, columnRank_eq_zero_of_rankZero]; omega
end GlobalTheory.Core.RkFamModel
