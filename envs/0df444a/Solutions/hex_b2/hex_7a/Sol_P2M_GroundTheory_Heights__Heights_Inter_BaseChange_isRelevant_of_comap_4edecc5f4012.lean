-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isRelevant_of_comap_4edecc5f4012
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:21:43.556459+00:00
-- url     : https://prove2.me/submissions/184b3f46-1e7a-4293-8393-eb32f643ef72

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
theorem _root_.solution {P0 : Ideal (MRing ι ℚ)} {Z : Ideal (MRing ι ℂ)} (hP : NumbersDVR.IsRelevant P0)
    (h : Z.comap (MvPolynomial.map (algebraMap ℚ ℂ)) = P0) : NumbersDVR.IsRelevant Z := by
  intro k
  obtain ⟨i, hi⟩ := hP k
  refine ⟨i, fun hX => hi ?_⟩
  rw [← h, Ideal.mem_comap, MvPolynomial.map_X]
  exact hX
end GroundTheory.Heights₂.Heights.Inter.BaseChange
