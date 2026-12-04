-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.unipU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:15:07.192999+00:00
-- url     : https://prove2.me/submissions/d96940bb-e1b9-425a-8538-b7b3d39cb6cc

import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Theorems.hex_76.hex_5d.Thm_PositivityTheory_ThKEnd_Grp_exists_proj
import Theorems.hex_b1.hex_3e.Thm_PositivityTheory_ThKEnd_Grp_gen_iff
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_e5.hex_b8.Thm_GlobalTheory_UnitVectorStabiliser_exists_proj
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
variable {W : Spc F E d} {U : Submodule E (Fin d → E)} {e f : Matrix (Fin d) (Fin d) E}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (U : Submodule E (Fin d → E)) : ∃ e f, unipU σ W U = triG σ W e f ∧ ∀ m, m ∈ unipU σ W U ↔
    (∀ u ∈ U, mat m *ᵥ incV F u = incV F u) ∧ ∀ z : Fin d → E, (∀ u ∈ U, form σ W.J z u = 0) →
      mat m *ᵥ incV F z - incV F z ∈ Submodule.span (AE F E) (incV F '' (U : Set (Fin d → E))) := by
  obtain ⟨e, e1, e2⟩ := exists_proj U
  obtain ⟨f, f1, f2⟩ := exists_proj (perp σ W.J U)
  have h : unipU σ W U = triG σ W e f := by
    rw [← Subgroup.closure_eq (triG σ W e f)]
    exact congrArg Subgroup.closure (Set.ext (gen_iff e1 e2 f1 f2))
  exact ⟨e, f, h, fun m => h ▸ (gen_iff e1 e2 f1 f2 m).symm⟩
end PositivityTheory.ThKEnd.Grp
