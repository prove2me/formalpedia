-- Prove2me | solution 1 for GlobalTheory.Core.Rk.FamInh.fam_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:36.691554+00:00
-- url     : https://prove2.me/submissions/9b13650d-04c7-4070-a4bf-edded858a977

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
theorem _root_.solution (p' : LvP) (s : ℂ) {ε : ℝ} (hε : 0 ≤ ε) : (fam p (fun _ => 0) s).RKRoomOver (cls p' 0 1) ε := by
  obtain ⟨C, h⟩ := exists_const (Real.log (xOf p)) (Real.log p'.T) hε
  exact ⟨C, C, fam_someAt p _ _ 1 fun x hx t =>
    ⟨recd p' t 0 0 1, (), ⟨t, rfl⟩, (recd_sameWord ..).2 ⟨rfl, rfl⟩, h x hx, (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩
end GlobalTheory.Core.Rk.FamInh
