-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_congrAll_apply_1661178cd4ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:31:11.916783+00:00
-- url     : https://prove2.me/submissions/97843b0a-0605-42fe-9b0b-1a4bbd35dfca

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar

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
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (g : GL (Fin n) (R ⊗[K] E)) (X : FrameSp K E R (Fin n) n) :
    Chart.toM (congrAll g X) =
      cTr K E R (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) * Chart.toM X *
        (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) := by
  show Chart.toM (frameMulHom K E R (Fin n) n g (frameSMulHom K E R (Fin n) n (ctGL K E R n g) X)) = _
  rw [frameMulHom_apply, frameSMulHom_apply]
  rfl
end GroundTheory.Heights₂.Theta.SwmCone
