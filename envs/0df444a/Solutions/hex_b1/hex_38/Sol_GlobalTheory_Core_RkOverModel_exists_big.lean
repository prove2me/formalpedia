-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.exists_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:19.813555+00:00
-- url     : https://prove2.me/submissions/58cfb2d1-be25-42e1-b475-9737fbd13de1

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_Core_Rk_FamInh_exists_lvP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution : ∃ q : ℝ → LvP, ∀ x, Real.exp x < (q x).T := by
  choose f hf using exists_lvP
  exact ⟨fun x => f ⌈Real.exp x⌉₊, fun x => lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hf _)⟩
end GlobalTheory.Core.RkOverModel
