-- Prove2me | solution 2 for GlobalTheory.LamTie.ExpCond.mem_below
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:19.841079+00:00
-- url     : https://prove2.me/submissions/8a30d8a6-1cca-4bcb-9d20-70b932bfbfc8

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.ExpCond
variable {E : Type} [Field E] [NumberField E]
theorem solution (w : HeightOneSpectrum (𝓞 E)) (p : ℕ) : (p : OF E) ∈ (below w).asIdeal ↔ (p : 𝓞 E) ∈ w.asIdeal := by 
  exact Iff.rfl
