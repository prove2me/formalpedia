-- Prove2me | solution 1 for PositivityTheory.ThKR.PMod.continuous_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:43:37.81387+00:00
-- url     : https://prove2.me/submissions/148e91af-90a8-44ac-affa-4899a1d29445

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_69.hex_fc.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelAbs
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_b6.hex_87.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelParMod
import Theorems.hex_fc.hex_f8.Thm_PositivityTheory_ThKR_PMod_sigR_algebraMap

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
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.PMod
open PositivityTheory.ThKR.Sieg (Fr eich scalM msMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tr_RE t2_space_adele_tensor lc_RE sc_RE msMat
attribute [local instance] PositivityTheory.ThKR.PMod.bsMat
attribute [local instance] PositivityTheory.ThKR.PMod.invTwo
variable (σ : E →ₐ[F] E)
namespace PositivityTheory.ThKR.PMod
theorem _root_.solution : Continuous (sigR (AF F) σ) := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  let L : (AF F ⊗[F] E) →ₗ[AF F] (AF F ⊗[F] E) :=
    { toFun := sigR (AF F) σ
      map_add' := map_add _
      map_smul' := fun c x => by
        rw [Algebra.smul_def, map_mul, sigR_algebraMap, ← Algebra.smul_def]
        rfl }
  exact IsModuleTopology.continuous_of_linearMap L
end PositivityTheory.ThKR.PMod
