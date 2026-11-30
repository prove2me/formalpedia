-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comap_extC_2984c1ec4fc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:30:32.804678+00:00
-- url     : https://prove2.me/submissions/a076d0c0-f35c-4692-b057-4dd4281638a2

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_19.hex_50.Thm_ReciprocityTheory_AnForm_R_comap_of_mem_minimalPrimes_extC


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
theorem _root_.solution {P0 : Ideal (MRing ι ℚ)} [P0.IsPrime] {Z : Ideal (MRing ι ℂ)}
    (hZ : Z ∈ (extC P0).minimalPrimes) : Z.comap (MvPolynomial.map (algebraMap ℚ ℂ)) = P0 :=
  ReciprocityTheory.AnForm.R.comap_of_mem_minimalPrimes_extC P0 Z hZ
end GroundTheory.Heights₂.Heights.Inter.BaseChange
