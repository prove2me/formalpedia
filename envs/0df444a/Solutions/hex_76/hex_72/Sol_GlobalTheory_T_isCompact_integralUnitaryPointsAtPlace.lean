-- Prove2me | solution 1 for GlobalTheory.T.isCompact_integralUnitaryPointsAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:21:40.741511+00:00
-- url     : https://prove2.me/submissions/8b8c45f9-fb82-46cc-b95b-3e6dd8e171f6

import Mathlib
import Definitions.hex_46.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlace
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlaceStatement
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_OrbFinAf_isCompact_IntV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p), IsCompact (IntV G v) := by
  first | (exact @GlobalTheory.OrbFinAf.isCompact_IntV) | (exact GlobalTheory.OrbFinAf.isCompact_IntV) | (intros; apply GlobalTheory.OrbFinAf.isCompact_IntV  <;> assumption)
end _root_.GlobalTheory.T
