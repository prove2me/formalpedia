-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:08.246316+00:00
-- url     : https://prove2.me/submissions/64d204f5-9b42-43d0-808e-817716c688c2

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_87.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comap_extC_2984c1ec4fc9
import Theorems.hex_b2.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isRelevant_of_comap_4edecc5f4012
import Theorems.hex_72.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomogIdeal_extC_09a3e5983cf7
import Theorems.hex_1d.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_isMultiHomogIdeal_of_mem_minimalPrimes_1a5a33e9bb16
import Theorems.hex_cb.hex_c4.Thm_ReciprocityTheory_AnForm_R_ringKrullDim_of_mem_minimalPrimes_extC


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
theorem _root_.solution {P0 : Ideal (MRing ι ℚ)} {e : ℕ} (hP : IsProjVarQ P0 e)
    {Z : Ideal (MRing ι ℂ)} (hZ : Z ∈ (extC P0).minimalPrimes) : IsProjVar Z e := by
  have := hP.1.isPrime
  refine ⟨⟨hZ.1.1, FieldNumbers.PFContracted.isMultiHomogIdeal_of_mem_minimalPrimes
    (isMultiHomogIdeal_extC hP.1.multiHomog) hZ, isRelevant_of_comap hP.1.relevant (comap_extC hZ)⟩, ?_⟩
  rw [← hP.2]
  exact ReciprocityTheory.AnForm.R.ringKrullDim_of_mem_minimalPrimes_extC P0 Z hZ
end GroundTheory.Heights₂.Heights.Inter.BaseChange
