-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrHom_2aa55992c6f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:52:25.438424+00:00
-- url     : https://prove2.me/submissions/ef73b200-1532-4921-84dc-691d797b4d32

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_86.hex_0b.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrAll_1957f8ffc9cb
import Theorems.hex_46.hex_19.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_splitHom_congr_6549ff8c27ac
import Theorems.hex_34.hex_d2.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_congrPair_4c70f98f0c37
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_conj_47ce678835b2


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
variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (hR : ¬ DiscreteTopology R) (g : GL (Fin n) (R ⊗[K] E)) :
    addEquivAddHaarChar (congrHom K E R n g) = modE R (Matrix.GeneralLinearGroup.det g) ^ n := by
  have hconj : ((splitHom K E R n).symm.trans (congrPair K E R n g)).trans (splitHom K E R n) =
      congrAll g := by
    ext X
    show splitHom K E R n (congrPair K E R n g ((splitHom K E R n).symm X)) = congrAll g X
    rw [show congrPair K E R n g ((splitHom K E R n).symm X) =
      (congrHom K E R n g ((splitHom K E R n).symm X).1,
        congrHom K E R n g ((splitHom K E R n).symm X).2) from rfl, splitHom_congr,
      ContinuousAddEquiv.apply_symm_apply]
  have h1 := WmSysEquiv.addEquivAddHaarChar_conj (splitHom K E R n) (congrPair K E R n g)
  rw [hconj, addEquivAddHaarChar_congrAll hR, addEquivAddHaarChar_congrPair] at h1
  have h2 := congrArg NNReal.sqrt h1
  rw [← pow_two, NNReal.sqrt_sq, NNReal.sqrt_sq] at h2
  exact h2.symm
end GroundTheory.Heights₂.Theta.SwmCone
