-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.weak_of_room
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:15.280001+00:00
-- url     : https://prove2.me/submissions/388053fb-3988-4b92-a6b0-60b179b79aa7

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_Core_RkFamModel_rk_share
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_Core_RkFamModel_someAt_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution (F : Pts) {ε : ℝ} (hε : 0 < ε) (h : F.RKRoom ε) : F.RKWeak ε := by
  obtain ⟨CR, CT, h⟩ := h
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop (by linarith : 0 < 12 * ε)).eventually_ge_atTop (max CR 2)).and (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨CT, someAt_mono F x₁ (fun x hx i u h => ?_) h⟩
  obtain ⟨h1, h0⟩ := hx₁ x hx
  have e : x ^ (13 * ε) = x ^ (12 * ε) * x ^ ε := by rw [← Real.rpow_add h0]; ring_nf
  have hp : 0 < x ^ ε := Real.rpow_pos_of_pos h0 _
  refine ⟨⟨?_, h.1.2⟩, rk_share h.2 ?_⟩
  · have := h.1.1
    have h2 : CR * x ^ ε ≤ x ^ (12 * ε) * x ^ ε := mul_le_mul_of_nonneg_right (le_of_max_le_left h1) hp.le
    linarith
  · rw [Real.rpow_neg h0.le, one_div]
    exact inv_anti₀ (by norm_num) (le_of_max_le_right h1)
end GlobalTheory.Core.RkFamModel
