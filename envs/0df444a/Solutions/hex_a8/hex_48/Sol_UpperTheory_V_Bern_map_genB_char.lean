-- Prove2me | solution 1 for UpperTheory.V.Bern.map_genB_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:32.689208+00:00
-- url     : https://prove2.me/submissions/1492145c-8e28-4563-8ebb-69789bd3110c

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Bern_map_genB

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
theorem _root_.solution {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {N : ℕ} (f : R →+* S) (k : ℕ)
    (χ : DirichletCharacter R N) : f (genB k χ) = genB k (χ.ringHomComp f : ZMod N → S) := by
  rw [map_genB]
  congr 1
end UpperTheory.V.Bern
