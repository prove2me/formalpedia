-- Prove2me | solution 1 for GlobalTheory.T.dense_compact_support_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:36.227735+00:00
-- url     : https://prove2.me/submissions/0f1ded72-7b71-40e9-a269-3cdb17f3d195

import Mathlib
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartz
import Mathlib
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartzStatement
import Theorems.hex_97.hex_b3.Thm_GlobalTheory_dense_hasCompactSupport_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Dense {φ : SchwartzMap V ℂ | HasCompactSupport (⇑φ)} := by
  first | exact @GlobalTheory.dense_hasCompactSupport_schwartz | exact GlobalTheory.dense_hasCompactSupport_schwartz | (intros; apply GlobalTheory.dense_hasCompactSupport_schwartz <;> assumption)
end _root_.GlobalTheory.T
