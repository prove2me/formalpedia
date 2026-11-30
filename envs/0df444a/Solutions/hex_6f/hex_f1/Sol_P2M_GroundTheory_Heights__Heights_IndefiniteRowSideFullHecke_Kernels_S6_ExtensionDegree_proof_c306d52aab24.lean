-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_S6_ExtensionDegree_proof_c306d52aab24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:38.302861+00:00
-- url     : https://prove2.me/submissions/782e098a-335b-4376-8e93-065ecaaf4d92

import Mathlib
import Definitions.hex_25.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StdCoordMapInjective
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_1d.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DegreeTopEqArithDegree
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_c0.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DegreeRangeIncl
import Theorems.hex_71.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Kernels_HermitianExtension_degree_range_incl_0fb1c2c0025b
import Theorems.hex_40.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HermitianBundle_degree_top_eq_arithDegree_8d3e6fe17684
import Theorems.hex_15.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HermitianExtension_arithDegree_eq_add_d3246defcd21


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
open NumberField TensorProduct GroundTheory.Heights₂.Heights
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
namespace S6.ExtensionDegree
theorem _root_.solution : S6.ExtensionDegree.Statement := by
  intro K _ _ E' E E'' Y
  rw [HermitianBundle.degree_top_eq_arithDegree, HermitianBundle.degree_top_eq_arithDegree,
    HermitianExtension.degree_range_incl, Y.arithDegree_eq_add]
  ring
end S6.ExtensionDegree
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kernels
