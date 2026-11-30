-- Prove2me | solution 1 for GlobalTheory.pow_idempotent_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:19.783686+00:00
-- url     : https://prove2.me/submissions/762f7b11-6539-4bd1-af3e-223f7ff5b1f3

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootOfUnitZeroDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] {g : R} (hg : IsIdempotentElem g)
    (a b : R) (n : ℕ) : (g * a + (1 - g) * b) ^ n = g * a ^ n + (1 - g) * b ^ n := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [pow_succ, ih]
    linear_combination (a ^ n * a + b ^ n * b - a ^ n * b - b ^ n * a) * hg.eq
end GlobalTheory
