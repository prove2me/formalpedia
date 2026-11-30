-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentDegree_proof_d753103a28f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:49.757758+00:00
-- url     : https://prove2.me/submissions/d212e6fd-6db1-4c0d-b0b3-06cbe7185478

import Mathlib
import Definitions.hex_65.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentDegree
import Definitions.hex_56.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResInt
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_ea.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentDegree
import Theorems.hex_1a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0
import Theorems.hex_5f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_of_isArithVar_5640a3c8ef08
import Theorems.hex_aa.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_of_isSmoothHerm_ffcf1c51959d
import Theorems.hex_73.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ComponentDegree
theorem _root_.solution (h₁ : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.Degrees.Statement)
    (h₂ : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.ResExists.Statement) (h₃ : ComponentResInt.Statement) :
    ComponentDegree.Statement := by
  intro K _ _ ι _ P e L W hP hL hW
  have hW' : W ∈ (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.extC
      (P.map (MvPolynomial.map (Int.castRingHom ℚ)))).minimalPrimes := by
    rw [extC_map_rat_eq_map_complex]
    exact hW
  have hV : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.IsProjVar W e :=
    GroundTheory.Heights₂.Heights.Inter.BaseChange.isProjVar_of_mem_minimalPrimes
      (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isProjVarQ_of_isArithVar hP) hW'
  have hR := h₂ K ι W e hV
  rw [h₃ K ι P e L W hP hL hW hR]
  exact h₁ K ι W e L hV hR fun j =>
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isSmoothMetric_of_isSmoothHerm W (L j) (hL j)
end ComponentDegree
end GroundTheory.Heights₂.Heights.HilbertSamuel
