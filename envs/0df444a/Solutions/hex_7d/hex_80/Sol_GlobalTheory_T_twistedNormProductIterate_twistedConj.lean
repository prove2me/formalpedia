-- Prove2me | solution 1 for GlobalTheory.T.twistedNormProductIterate_twistedConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:16.068145+00:00
-- url     : https://prove2.me/submissions/f8276a3e-274b-4c16-9fdf-9898296bb889

import Mathlib
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConjStatement
import Theorems.hex_e8.hex_fd.Thm_GlobalTheory_LKMid_nrmG_twConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {H : Type} [Group H] (θ : H →* H) (r : ℕ) (δ g : H), nrmG θ r (g⁻¹ * δ * θ g) = g⁻¹ * nrmG θ r δ * (⇑θ)^[r] g ∧ δ * θ (nrmG θ r δ) = nrmG θ r δ * (⇑θ)^[r] δ := by
  first | (exact @GlobalTheory.LKMid.nrmG_twConj) | (exact GlobalTheory.LKMid.nrmG_twConj) | (intros; apply GlobalTheory.LKMid.nrmG_twConj  <;> assumption)
end _root_.GlobalTheory.T
