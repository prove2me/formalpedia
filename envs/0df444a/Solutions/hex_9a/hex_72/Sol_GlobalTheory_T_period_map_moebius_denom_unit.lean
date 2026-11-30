-- Prove2me | solution 1 for GlobalTheory.T.period_map_moebius_denom_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:37:45.790892+00:00
-- url     : https://prove2.me/submissions/8c9ed8ad-0d5c-4afa-ad1f-20dfe5fd2a91

import Mathlib
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_SiegelAction_den_isUnit_of_isPeriodMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ b ∈ B, IsUnit (den γ (τ b)) := by
  first | exact @GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap | exact GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap | (intros; apply GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap <;> assumption)
end _root_.GlobalTheory.T
