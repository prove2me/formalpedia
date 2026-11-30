-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_proof_e753da75b38e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:44:39.539826+00:00
-- url     : https://prove2.me/submissions/69f112a6-49be-4ce3-874e-adc95284e3eb

import Mathlib
import Definitions.hex_67.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDegreePositive
import Definitions.hex_6b.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbertDimZero
import Definitions.hex_5f.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntersectionRecursion
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_61.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDegreePositive
import Theorems.hex_35.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_pos_40860eca4d99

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
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace DegreePositive
theorem _root_.solution : DegreePositive.Statement := by
  intro F _ ι₀ _ q D hq hd
  exact DegreePositive.pos D q hq hd
end DegreePositive
end GroundTheory.Heights₂.Heights.HilbertSamuel
