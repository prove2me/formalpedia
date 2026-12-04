-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrAll_1957f8ffc9cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:23:44.166015+00:00
-- url     : https://prove2.me/submissions/3dc5199e-2f09-4d48-93b0-0702467c2ce6

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_b2.hex_55.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_frameMulHom_9c958f2eb323
import Theorems.hex_19.hex_5c.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_frameSMulHom_eq_eb4d88e4da73
import Theorems.hex_88.hex_72.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_modE_conj_e2f7f8f0f99d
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (hR : ¬ DiscreteTopology R) (g : GL (Fin n) (R ⊗[K] E)) :
    addEquivAddHaarChar (congrAll g) =
      modE R (Matrix.GeneralLinearGroup.det g) ^ n * modE R (Matrix.GeneralLinearGroup.det g) ^ n := by
  rw [congrAll, addEquivAddHaarChar_trans, addEquivAddHaarChar_frameSMulHom_eq hR,
    addEquivAddHaarChar_frameMulHom hR, Fintype.card_fin]
  congr 2
  refine modE_conj _ _ ?_
  show (cTr K E R (g : Matrix (Fin n) (Fin n) (R ⊗[K] E))).det = _
  exact Chart.det_cT _
end GroundTheory.Heights₂.Theta.SwmCone
