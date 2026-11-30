-- Prove2me | solution 1 for UpperTheory.V.Bern.genB_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:27:48.531703+00:00
-- url     : https://prove2.me/submissions/df53a2aa-1b67-4bf2-8488-f4c6154b13c2

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (k : ℕ) (Φ : ZMod N → R) (A : Subalgebra ℚ R)
    (h : ∀ a, Φ a ∈ A) : genB k Φ ∈ A  := by
  unfold genB
  exact Subalgebra.sum_mem _ fun a _ => A.mul_mem (h _) (A.algebraMap_mem _)
