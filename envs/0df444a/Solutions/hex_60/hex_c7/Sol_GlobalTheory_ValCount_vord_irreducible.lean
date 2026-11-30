-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:53.631614+00:00
-- url     : https://prove2.me/submissions/051ca14b-2bb3-4576-af6d-6eed2b37a3cb

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_d2.hex_b8.Thm_GlobalTheory_ValCount_vord_eq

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
theorem _root_.solution (V : ValuationSubring L) [IsDiscreteValuationRing V] {a : V} (ha : Irreducible a) :
    vord V (a : L) = 1 := by
  rw [vord_eq]
  exact (congrArg WithZero.log (Ring.ordFrac_irreducible (K := L) ha)).trans (WithZero.log_exp _)
end GlobalTheory.ValCount
