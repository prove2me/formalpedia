-- Prove2me | solution 1 for UpperTheory.V.Bern.den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:40.72857+00:00
-- url     : https://prove2.me/submissions/a8322c61-45ee-476a-84c0-51219ed0c284

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar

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
open UpperTheory UpperTheory.V UpperTheory.V.Bern
namespace UpperTheory.V.Bern
theorem _root_.solution {N : ℕ} (hN : 0 < N) (k : ℕ) : 0 < den N k := by
  unfold den
  exact Nat.mul_pos hN (primorial_pos _)
end UpperTheory.V.Bern
