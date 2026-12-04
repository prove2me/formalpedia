-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_modE_det_unitary_3bd49f0c7b75
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:45.34248+00:00
-- url     : https://prove2.me/submissions/cf30f1af-a609-45be-b983-6f841fabdaf4

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_bf.hex_ee.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_absF_mul_998a0816fc99
import Theorems.hex_3c.hex_d0.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_absF_one_9124bdf6c6a5
import Theorems.hex_d4.hex_79.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc
import Theorems.hex_6c.hex_f5.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_norm_conjBase_8f860206bd49
import Theorems.hex_fe.hex_cf.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_conjBase_det_mul_det_eq_one_a04743018207

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution {Q : Matrix ι ι E} (hQ : IsUnit Q.det) (h : GL ι (R ⊗[K] E))
    (hh : h ∈ unitaryPoints K E Q R) : modE R (Matrix.GeneralLinearGroup.det h) = 1 := by
  have h1 := congrArg (Algebra.norm R) (conjBase_det_mul_det_eq_one hQ h hh)
  rw [map_mul, norm_conjBase, map_one] at h1
  have h2 := congrArg IndefiniteRowSideFullHecke.WmSys.absF h1
  rw [absF_mul, absF_one] at h2
  rw [modE_eq_absF]
  set x := IndefiniteRowSideFullHecke.WmSys.absF (Algebra.norm R (h : Matrix ι ι (R ⊗[K] E)).det)
  have h3 : (x : ℝ) * x = 1 := by exact_mod_cast h2
  have h4 : (x : ℝ) = 1 := by nlinarith [x.2]
  exact NNReal.eq h4
end GroundTheory.Heights₂.Theta.SwmCone
