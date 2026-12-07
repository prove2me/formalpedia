-- Prove2me | solution 1 for PositivityTheory.ThKEst.lintegral_sq_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:46:29.582051+00:00
-- url     : https://prove2.me/submissions/90e9bdd5-dc90-4ee3-a4a5-53bf1fe41b54

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefEq
import Theorems.hex_62.hex_87.Thm_PositivityTheory_ThKEst_lintegral_sq_schwartz_gen
import Theorems.hex_29.hex_7d.Thm_GlobalTheory_WeilAdm_HaarSplit_volume_isAddHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open scoped Classical
namespace PositivityTheory.ThKEst
theorem _root_.solution (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) : ∫⁻ z, ‖f z‖ₑ ^ 2 ≠ ⊤ := by
  have h0 : BorelSpace (mixedEmbedding.mixedSpace F) := Prod.borelSpace
  exact lintegral_sq_schwartz_gen Pi.borelSpace _ (GlobalTheory.WeilAdm.HaarSplit.volume_isAddHaar F κ) f
end PositivityTheory.ThKEst
