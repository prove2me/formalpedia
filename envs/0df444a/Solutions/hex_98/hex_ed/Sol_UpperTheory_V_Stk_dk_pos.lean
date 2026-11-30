-- Prove2me | solution 1 for UpperTheory.V.Stk.dk_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:29:19.369863+00:00
-- url     : https://prove2.me/submissions/ba61dda1-da52-4bf2-82df-1a162f7c62c2

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Stk
open UpperTheory.V.Bern
namespace UpperTheory.V.Stk
theorem _root_.solution {k : ℕ} (hk : 0 < k) : 0 < dk k := by
  unfold dk
  exact Nat.mul_pos (by omega) (primorial_pos _)
end UpperTheory.V.Stk
