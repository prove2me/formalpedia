-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_open_f0f195b454fe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T04:11:40.674557+00:00
-- url     : https://prove2.me/submissions/12bf0beb-a6e8-4d8e-910b-79ccfd8e4a71

import Mathlib
import Definitions.hex_62.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHSFull
import Definitions.hex_08.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelSectionsLarge
import Definitions.hex_94.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelChartPoly
import Definitions.hex_76.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelOneStep
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHSClosed
import Theorems.hex_46.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Targets_RelSectionsLarge_full_ea8853a73021
import Theorems.hex_ff.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_leaves_e88e92702a77
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (hC : KH.CondStatement) (hG : GridSeparation.Statement)
    (hL2 : SectionL2Lattice.Statement) (hP : TensorPowerL2Degree.Statement)
    (hM : NefCountAlongMultiples.Statement) (hS : NefSmallSectionEventually.Statement)
    (hApx : NefSmallApprox.Statement) (hCurve : NefCountUpperCurve.Statement) :
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement := by
  first
  | exact (P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_leaves_e88e92702a77 hC hG P2M_GroundTheory_Heights__Heights_Targets_RelSectionsLarge_full_ea8853a73021 hL2 hP hM hS hApx hCurve)
  | (intros; exact (P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_leaves_e88e92702a77 hC hG P2M_GroundTheory_Heights__Heights_Targets_RelSectionsLarge_full_ea8853a73021 hL2 hP hM hS hApx hCurve))
  | (apply P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_leaves_e88e92702a77 <;> first | assumption | infer_instance)
