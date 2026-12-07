-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.win_not_room
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:14.060462+00:00
-- url     : https://prove2.me/submissions/6cf13068-62a9-41d6-a0ea-251507d5e01a

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_Core_RkFamModel_rankCondition_rankOne_iff_eq_zero
import Theorems.hex_3c.hex_5a.Thm_GlobalTheory_Core_RkFamModel_recd_sameTops
import Theorems.hex_b1.hex_38.Thm_GlobalTheory_Core_RkOverModel_exists_big
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_Core_RkOverModel_ev_lt
import Theorems.hex_28.hex_3c.Thm_GlobalTheory_Core_RkOverModel_lower_end
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
import Theorems.hex_b9.hex_99.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_rkWeakOver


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
theorem _root_.solution (p : LvP) {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1 / 52) :
    ∃ F : Pts, F.RKAll ∧ F.RKWin ∧ ¬ F.RKRoom ε ∧ ¬ F.RKRoomOver (cls p 0 1) ε := by
  obtain ⟨q, hq⟩ := exists_big
  refine ⟨famQ q, ⟨0, fun _ _ _ => ⟨(), (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩,
    ⟨0, fun x _ _ u₀ hu => ⟨(Formalism.BasicNotions.Examples₂.R0.ofNat u₀), Formalism.BasicNotions.Examples₂.R0.val_ofNat_of_lt hu, (recd_sameTops ..).2 rfl, (), (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩,
    ?_, fun h => lower_end p q hq hε (h.rkWeakOver h0)⟩
  rintro ⟨CR, CT, h⟩
  obtain ⟨x₀, h⟩ := h.exists
  obtain ⟨x₁, hx₁⟩ := ev_lt (CT * 2) 0 (by linarith : ε < 1)
  obtain ⟨i, u, ⟨-, h3⟩, -⟩ := h (max x₀ x₁) (le_max_left _ _) ⟨(0 : Formalism.BasicNotions.Examples₂.R0.A)⟩
  have h1 := hx₁ _ (le_max_right x₀ x₁)
  have h5 := hq (max x₀ x₁)
  have h6 : max x₀ x₁ < Real.log ((q (max x₀ x₁)).T : ℝ) := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h5)).2 h5
  have h4 : Real.log ((q (max x₀ x₁)).T : ℝ) ≤ CT * (2 : ℕ) * (max x₀ x₁) ^ ε := h3
  push_cast at h4
  linarith
end GlobalTheory.Core.RkOverModel
