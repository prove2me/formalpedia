-- Prove2me | solution 1 for GlobalTheory.T.finite_exceptional_places_over_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:09:30.957138+00:00
-- url     : https://prove2.me/submissions/cadf2e5c-9a9d-4fc9-99b0-a2791f63cecc

import Mathlib
import Definitions.hex_8c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteExceptionalPlacesOverPrime
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_2c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteExceptionalPlacesOverPrimeStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_PlacesExc_finite_exceptional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (l : ℕ), l.Prime → ∃ F : Finset (PlE D.host), ∀ v, v ∉ F → v ∉ placesOver D.host.E l ∧ v ∉ placesS D l := by
  first | exact @GlobalTheory.PlacesExc.finite_exceptional | exact GlobalTheory.PlacesExc.finite_exceptional | (intros; apply GlobalTheory.PlacesExc.finite_exceptional <;> assumption)
end _root_.GlobalTheory.T
