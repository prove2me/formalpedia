-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:59.01706+00:00
-- url     : https://prove2.me/submissions/ff3ea2a1-8d1d-4856-b82d-581adf53243c

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_ValCount_vord_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) : vord V 1 = 0 := by
  have := vord_mul V (one_ne_zero (α := L)) one_ne_zero
  rw [mul_one] at this
  omega
end GlobalTheory.ValCount
