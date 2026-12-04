-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousOn_shiftT_0ce4c87ea98c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:39:50.816411+00:00
-- url     : https://prove2.me/submissions/b9d42ecf-9d6d-4efe-90b1-b2804b885973

import Mathlib
import Definitions.hex_7b.hex_3f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_Imports
import Definitions.hex_a7.hex_35.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousOnChartProjM
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Theorems.hex_56.hex_3f.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_ofM_161100ec2af7
import Theorems.hex_ba.hex_6e.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuous_framePair_left_992bad96f433
import Theorems.hex_1f.hex_6a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_mulM_4a22b44c69c9
import Theorems.hex_05.hex_24.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_matrix_inv_A_5df8fd836ce8
import Theorems.hex_87.hex_dc.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open MeasureTheory Topology Filter Set Matrix TensorProduct GroundTheory.Automorphic FibreMeasure
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {H : Matrix ι ι E}
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {Z : Matrix ι (Fin p) (R ⊗[K] E)}
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution (S : HermSp K E R p) :
    ContinuousOn (fun X : FrameSp K E R ι p ↦
      (ofM (shiftT (H := H) Z (toM X) S.mat) : FrameSp K E R (Fin p) p)) (chartSet R p H Z) := by
  intro X hX
  refine ContinuousAt.continuousWithinAt ?_
  have hu : IsUnit (cT K E R (framePair K E R H Z (toM X))).det := by
    rw [det_cT]
    exact hX.map _
  have hc : Continuous (fun X : FrameSp K E R ι p ↦ cT K E R (framePair K E R H Z (toM X))) :=
    ((continuous_framePair_left Z).matrix_map (continuous_conjBase R)).matrix_transpose
  have hinv : ContinuousAt (fun X : FrameSp K E R ι p ↦ (cT K E R (framePair K E R H Z (toM X)))⁻¹) X :=
    ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv_A hRu hRi _ hu) hc.continuousAt
  exact continuous_ofM.continuousAt.comp (continuousAt_mulM hinv continuousAt_const)
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
