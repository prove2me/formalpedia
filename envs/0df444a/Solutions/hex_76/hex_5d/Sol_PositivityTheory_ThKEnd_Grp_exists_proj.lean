-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:51:10.597916+00:00
-- url     : https://prove2.me/submissions/6ef84981-7cae-4533-8012-fc09b643392d

import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (U : Submodule E (Fin d → E)) : ∃ e : Matrix (Fin d) (Fin d) E, (∀ z, e *ᵥ z ∈ U) ∧ ∀ u ∈ U, e *ᵥ u = u := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ p), fun z => ?_, fun u hu => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact (p z).2
  · exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨u, hu⟩)
end PositivityTheory.ThKEnd.Grp
