-- Prove2me | solution 2 for GlobalTheory.TypePlaceCover.mem_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:44.944352+00:00
-- url     : https://prove2.me/submissions/4db522a0-d36b-4151-8e4a-905a1d249a21

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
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
theorem solution (w : HeightOneSpectrum (𝓞 H.E)) (x : 𝓞 H.E) :
    x ∈ (conjPl H w).asIdeal ↔ conjInt H x ∈ w.asIdeal := by 
  exact Iff.rfl
