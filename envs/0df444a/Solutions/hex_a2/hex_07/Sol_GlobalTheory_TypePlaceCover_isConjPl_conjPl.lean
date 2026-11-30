-- Prove2me | solution 1 for GlobalTheory.TypePlaceCover.isConjPl_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:53:25.497909+00:00
-- url     : https://prove2.me/submissions/19735358-82e8-4084-9e2c-c087996a84da

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_TypePlaceCover_mem_conjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypePlaceCover
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.TypePlaceCover
theorem _root_.solution (w : HeightOneSpectrum (𝓞 H.E)) : IsConjPl H w (conjPl H w) := by
  intro x y hxy
  have : y = conjInt H x := RingOfIntegers.ext hxy
  rw [mem_conjPl, this, conjInt_conjInt]
end GlobalTheory.TypePlaceCover
