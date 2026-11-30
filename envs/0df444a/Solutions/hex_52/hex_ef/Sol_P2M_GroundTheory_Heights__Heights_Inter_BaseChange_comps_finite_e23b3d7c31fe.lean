-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_finite_e23b3d7c31fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:03:36.785481+00:00
-- url     : https://prove2.me/submissions/cc0e7eed-b70c-448f-83cf-1207a0920de6

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.BaseChange
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal (MRing ι R))
    (f : MRing ι R) : (comps P f).Finite :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (P ⊔ Ideal.span {f})).subset fun _ h => h.1
end GroundTheory.Heights₂.Heights.Inter.BaseChange
