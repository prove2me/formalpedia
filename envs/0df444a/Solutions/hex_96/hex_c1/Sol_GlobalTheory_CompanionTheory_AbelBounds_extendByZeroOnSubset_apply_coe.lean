-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AbelBounds.extendByZeroOnSubset_apply_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:23:37.1597+00:00
-- url     : https://prove2.me/submissions/ad1a2578-f6d3-4b50-bd93-59b5f80cd91b

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelBounds
namespace GlobalTheory.CompanionTheory.AbelBounds
theorem _root_.solution {N : ℕ} (f : Fin N → ℝ) (k : Fin N) : ext0 f k = f k := by
  simp [ext0]
end GlobalTheory.CompanionTheory.AbelBounds
