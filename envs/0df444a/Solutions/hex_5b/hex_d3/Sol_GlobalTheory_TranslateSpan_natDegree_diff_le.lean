-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.natDegree_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:04:23.81964+00:00
-- url     : https://prove2.me/submissions/c4178b88-3120-40a1-937f-9dcf55b0717e

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (a b r : ℂ) (p : ℂ[X]) : (diff a b r p).natDegree ≤ p.natDegree := by
  unfold diff
  refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
  exact (natDegree_C_mul_le _ _).trans (natDegree_taylor _ _).le
end GlobalTheory.TranslateSpan
