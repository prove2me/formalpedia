-- Prove2me | solution 2 for Formalism.MainNotions.LemmaBAlt.Theta_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:47.391487+00:00
-- url     : https://prove2.me/submissions/fda9a8d1-b63b-47c1-b3d9-7a90f116445e

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
theorem solution {ι : Type} (A : ι → Fin k → Fin k → O) (x : KK O) :
    Theta (ι := ι) O A (C x) = C x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
