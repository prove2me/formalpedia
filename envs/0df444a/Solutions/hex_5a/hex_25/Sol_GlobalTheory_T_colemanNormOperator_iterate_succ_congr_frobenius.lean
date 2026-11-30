-- Prove2me | solution 1 for GlobalTheory.T.colemanNormOperator_iterate_succ_congr_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:28:45.944245+00:00
-- url     : https://prove2.me/submissions/0402fd47-4ad3-4d56-9ca3-7eb0eb02ec73

import Mathlib
import Definitions.hex_0f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobenius
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobeniusStatement
import Theorems.hex_15.hex_76.Thm_GlobalTheory_normOp_iterate_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → ∀ (h : PowerSeries R), IsUnit h → ∀ j : ℕ, ∃ r : PowerSeries R, (normOp p)^[j + 1] h = smap σ ((normOp p)^[j] h) + (p : PowerSeries R) ^ (j + 1) * r := by
  first | exact @GlobalTheory.normOp_iterate_congr | exact GlobalTheory.normOp_iterate_congr | (intros; apply GlobalTheory.normOp_iterate_congr <;> assumption)
end _root_.GlobalTheory.T
