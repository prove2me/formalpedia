-- Prove2me | solution 2 for UpperTheory.V.Bern.genB_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:03:31.366153+00:00
-- url     : https://prove2.me/submissions/acb612c1-34d0-434f-b734-4941f3615582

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
theorem _root_.solution {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (Φ : ZMod N → R) (A : Subalgebra ℚ R)
    (h : ∀ a, Φ a ∈ A) : genB k Φ ∈ A := by
  unfold genB
  exact A.sum_mem fun a _ => A.mul_mem (h _) (A.algebraMap_mem _)
end UpperTheory.V.Bern
