-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.At.inertia_props_of_idempotent_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:41:36.56019+00:00
-- url     : https://prove2.me/submissions/0d0318d3-e730-4117-b219-b7755cd4228e

import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.MainNotions.SumRepresentations.At
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.SumRepresentations.At
theorem _root_.solution {i : N.Loc} {r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))}
    {ρ : N.X i → (G H.E N.Om →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i} (h : GoodCongruenceObjects N r ρ π S) :
    IdempotentChoiceProperties N r ρ π S := by
  obtain ⟨c1, c2, c3, c4, c5, -, c7, c8, c9, c10, ⟨e1, e2, e3, -⟩, c12⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c7, c8, c9, c10, ⟨e1, e2, e3⟩, c12⟩
end Formalism.MainNotions.SumRepresentations.At
