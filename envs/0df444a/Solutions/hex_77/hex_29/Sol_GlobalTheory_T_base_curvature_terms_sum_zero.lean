-- Prove2me | solution 1 for GlobalTheory.T.base_curvature_terms_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:11:06.518217+00:00
-- url     : https://prove2.me/submissions/ac72ac50-93de-4212-b9fb-e36bb7150e8d

import Mathlib
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Theorems.hex_79.hex_4b.Thm_GlobalTheory_BaseSecondDeriv_baseD_baseD_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (β : Fin n → E) {φ : E → ℂ} {b : E}, ContDiffAt ℝ 2 φ b → ∀ (w : Ext (n + n + g)), ∑ i, (baseD β (fun b' => d10 φ b' (β i)) b (wedge (dt g i) w) + baseD β (fun b' => d01 φ b' (β i)) b (wedge (dtb g i) w)) = 0 := by
  first | exact @GlobalTheory.BaseSecondDeriv.baseD_baseD_eq_zero | exact GlobalTheory.BaseSecondDeriv.baseD_baseD_eq_zero | (intros; apply GlobalTheory.BaseSecondDeriv.baseD_baseD_eq_zero <;> assumption)
end _root_.GlobalTheory.T
