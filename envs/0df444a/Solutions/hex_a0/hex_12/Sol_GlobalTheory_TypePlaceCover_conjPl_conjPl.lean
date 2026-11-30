-- Prove2me | solution 1 for GlobalTheory.TypePlaceCover.conjPl_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:55:30.058759+00:00
-- url     : https://prove2.me/submissions/01e7838d-25fb-4703-807b-321c3b8a9a1a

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 H.E)) : conjPl H (conjPl H w) = w :=
  HeightOneSpectrum.ext (by ext x; rw [mem_conjPl, mem_conjPl, conjInt_conjInt])
end GlobalTheory.TypePlaceCover
