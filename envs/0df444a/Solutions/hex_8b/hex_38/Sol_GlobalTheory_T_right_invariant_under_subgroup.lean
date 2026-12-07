-- Prove2me | solution 1 for GlobalTheory.T.right_invariant_under_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:45.286953+00:00
-- url     : https://prove2.me/submissions/d6961116-ff08-478b-ad17-7c2e3ae8f094

import Mathlib
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_01.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroupStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_8c.hex_4d.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_invariant_of_compRed_quotTriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)), RStable G₀ S → CompRed G₀ S → QuotTriv G₀ S → ∀ φ ∈ S, ∀ k ∈ G₀, ∀ g, φ (g * k) = φ g := by
  first | exact @GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv | exact GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv | (intros; apply GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv <;> assumption)
end _root_.GlobalTheory.T
