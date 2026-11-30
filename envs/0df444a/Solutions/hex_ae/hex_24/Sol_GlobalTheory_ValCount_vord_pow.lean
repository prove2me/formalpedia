-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:00.499259+00:00
-- url     : https://prove2.me/submissions/9f0f7a79-180b-4c32-8291-5e4e2371447c

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_37.hex_a0.Thm_GlobalTheory_ValCount_vord_zpow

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
theorem _root_.solution (V : ValuationSubring L) (x : L) (n : ℕ) : vord V (x ^ n) = n * vord V x := by
  rw [← zpow_natCast, vord_zpow]
end GlobalTheory.ValCount
