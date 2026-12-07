-- Prove2me | solution 1 for GlobalTheory.Core.Rk.FamInh.fam_not_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:39.105073+00:00
-- url     : https://prove2.me/submissions/37e1cfa4-2b41-451f-8ef0-6eccb19fda87

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_Core_Rk_FamInh_recd_sameWord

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
open GlobalTheory.Core.Rk.FamInh
variable (p : LvP)
namespace GlobalTheory.Core.Rk.FamInh
theorem _root_.solution (p' : LvP) (s : ℂ) (ε : ℝ) :
    ¬ (fam p (fun _ => 0) s).RKRoomOver (cls p' 0 0) ε ∧ ¬ (fam p (fun _ => 0) s).RKRoomOver (cls p' 1 1) ε := by
  constructor
  · refine Pts.not_rkRoomOver ?_
    rintro x D u ⟨t, rfl⟩
    exact not_rankCondition_rankZero _ _ _ _ _
  · rintro ⟨CR, CT, h⟩
    obtain ⟨x₀, h⟩ := h.exists
    obtain ⟨i, u, D', u', ⟨t, rfl⟩, h2, -⟩ := h x₀ le_rfl ⟨(0 : R0.A)⟩
    exact absurd ((recd_sameWord p i 0 0 s u p' t 1 0 1 u').1 h2).2 zero_ne_one
end GlobalTheory.Core.Rk.FamInh
