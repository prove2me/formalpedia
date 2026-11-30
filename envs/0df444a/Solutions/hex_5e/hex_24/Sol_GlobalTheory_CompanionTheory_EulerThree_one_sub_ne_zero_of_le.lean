-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.one_sub_ne_zero_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:26:32.274732+00:00
-- url     : https://prove2.me/submissions/ea46ca09-60a9-494e-9316-5083da67d262

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) : 1 - x ≠ 0 := by
  intro h
  have : x = 1 := (sub_eq_zero.1 h).symm
  rw [this, norm_one] at hx
  norm_num at hx
end GlobalTheory.CompanionTheory.EulerThree
