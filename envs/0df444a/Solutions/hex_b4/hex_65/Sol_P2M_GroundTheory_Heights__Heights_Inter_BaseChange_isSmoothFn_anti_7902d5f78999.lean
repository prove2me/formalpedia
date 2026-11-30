-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isSmoothFn_anti_7902d5f78999
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:09:27.136408+00:00
-- url     : https://prove2.me/submissions/63f41e9b-5140-4be0-8f98-acab090b8c61

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_28.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_zPts_anti_dec33c3416cc
import Theorems.hex_f4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isLocSmooth_anti_7972bfb953ca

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
theorem _root_.solution {P Q : Ideal (MRing ι ℂ)} (h : P ≤ Q) {g : MCone ι → ℝ}
    (hg : IsSmoothFn P g) : IsSmoothFn Q g :=
  ⟨fun c hc z hz => hg.1 c hc z (zPts_anti h hz), isLocSmooth_anti h hg.2⟩
end GroundTheory.Heights₂.Heights.Inter.BaseChange
