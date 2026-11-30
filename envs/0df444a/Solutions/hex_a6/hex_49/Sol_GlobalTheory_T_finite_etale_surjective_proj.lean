-- Prove2me | solution 1 for GlobalTheory.T.finite_etale_surjective_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:56.841246+00:00
-- url     : https://prove2.me/submissions/cc747abc-7324-43d5-b305-98918fc15fdd

import Mathlib
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_a1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProjStatement
import Theorems.hex_05.hex_e4.Thm_GlobalTheory_Et_TrivTors_proj_finite_etale_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), n ≠ 0 → ∀ (V : Scheme.{0}), IsFinite (proj n V) ∧ Etale (proj n V) ∧ Surjective (proj n V) := by
  first | (exact @GlobalTheory.Et.TrivTors.proj_finite_etale_surjective) | (exact GlobalTheory.Et.TrivTors.proj_finite_etale_surjective) | (intros; apply GlobalTheory.Et.TrivTors.proj_finite_etale_surjective  <;> assumption)
end _root_.GlobalTheory.T
