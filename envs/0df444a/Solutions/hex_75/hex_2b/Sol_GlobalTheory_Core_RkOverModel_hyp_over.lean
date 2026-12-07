-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.hyp_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:41.792063+00:00
-- url     : https://prove2.me/submissions/3a3cd0b0-1363-449e-8c3d-104a95065b34

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_10.Thm_GlobalTheory_Core_Rk_FamInh_fam_not_over
import Theorems.hex_59.hex_45.Thm_GlobalTheory_Core_Rk_FamInh_fam_over
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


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
theorem _root_.solution (p p' : LvP) :
    HypAll (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 0) (fun _ F => F) (fun ε F => F.RKRoomOver (cls p' 0 1) ε) ∧
    ¬ HypEx (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 1) (fun _ F => F) (fun ε F => F.RKRoomOver (cls p' 0 0) ε) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ε h0 - F rfl
    exact fam_over p p' 0 h0.le
  · obtain ⟨ε, -, -, -, F, rfl, hF⟩ := h 1 one_pos
    exact (fam_not_over p p' 1 ε).1 hF
end GlobalTheory.Core.RkOverModel
