-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.two_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:12.881983+00:00
-- url     : https://prove2.me/submissions/5746c533-e880-4787-ae14-0bb3b89f0aaf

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
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (p p' : LvP) {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ (famTwo p).RKRoomOver (cls p' 0 1) ε ∧ (famTwo p).RKRoomOver (fun x D => cls p' 0 1 x D ∨ cls p' 1 1 x D) ε := by
  constructor
  · rintro ⟨CR, CT, x₀, h⟩
    obtain ⟨i, -, hs, u, D', u', ⟨t, rfl⟩, h2, -⟩ := h x₀ le_rfl ((0 : Formalism.BasicNotions.Examples₂.R0.A), (1 : Fin 2)) 0
      (show 0 < Formalism.BasicNotions.Examples₂.R0.n by decide)
    have a := (recd_sameTops p i.1 i.2 0 0 p 0 (1 : Fin 2) 0 0).1 hs
    have b := ((recd_sameWord p i.1 i.2 0 0 u p' t 0 0 1 u').1 h2).2
    rw [b] at a
    exact absurd a (by decide)
  · obtain ⟨C, h⟩ := exists_const (Real.log (xOf p)) (Real.log p'.T) hε
    refine ⟨C, C, 1, fun x hx i₀ u₀ hu => ⟨((Formalism.BasicNotions.Examples₂.R0.ofNat u₀), i₀.2), Formalism.BasicNotions.Examples₂.R0.val_ofNat_of_lt hu, (recd_sameTops ..).2 rfl, (),
      recd p' (Formalism.BasicNotions.Examples₂.R0.ofNat u₀) i₀.2 0 1, (), ?_, (recd_sameWord ..).2 ⟨rfl, rfl⟩, h x hx, (rankCondition_rankOne_iff_eq_zero ..).2 rfl⟩⟩
    obtain ⟨t, c⟩ := i₀
    fin_cases c
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
end GlobalTheory.Core.RkOverModel
