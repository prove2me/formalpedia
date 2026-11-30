-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.self_isGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:41.557427+00:00
-- url     : https://prove2.me/submissions/9297eaa9-1d94-437e-832b-2d38d1f462a6

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution : (GMod.self 𝒜).IsGr 𝒜 where
  smul_mem := fun ha hx => SetLike.mul_mem_graded (A := 𝒜) ha hx
  internal := DirectSum.Decomposition.isInternal 𝒜
  fin := Module.Finite.self R
end Formalism.MainNotions.V.Pf.V2.Calc.E4
