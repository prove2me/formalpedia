-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_infinitePlace_a05455fac501
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:42:04.725489+00:00
-- url     : https://prove2.me/submissions/60ae9b9f-252b-4d96-bc4e-6888a2202938

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_c5.hex_27.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_not_discreteTopology_of_norm_lt_one_1d0bbac2efa5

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
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (w : InfinitePlace K) : ¬ DiscreteTopology w.Completion := by
  have h2 : ‖(2 : w.Completion)‖ = 2 := by
    have := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) 2
    rw [← this, map_ofNat]
    norm_num
  have h20 : (2 : w.Completion) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h2
    norm_num at h2
  refine not_discreteTopology_of_norm_lt_one (x := (2 : w.Completion)⁻¹) (inv_ne_zero h20) ?_
  rw [norm_inv, h2]
  norm_num
end GroundTheory.Heights₂.Theta.SwmCone
