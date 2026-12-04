-- Prove2me | solution 1 for PositivityTheory.ThKEst.weilConv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:50.233245+00:00
-- url     : https://prove2.me/submissions/876e0ba7-0788-42a5-9ccb-c983f1c83de2

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Theorems.hex_86.hex_24.Thm_PositivityTheory_ThKEst_dom_facts
import Theorems.hex_7f.hex_b1.Thm_PositivityTheory_ThKEst_dom_sum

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hB : ThetaBasic) (hD : DomWeil) (hF : SoFin) : WeilConv := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp hc
  have hDom := hD F E σ B n d X W M χX χW om r s r' s' hp hc
  obtain ⟨-, hsch, -, -⟩ := hF F E σ B n d X W M χX χW om r s r' s' hp
  refine ⟨fun Φ hΦ => ?_, fun φ hφ h => (dom_facts hB hp hDom hφ hφ).2 h⟩
  obtain ⟨m, f, φ, hφ, rfl⟩ := hsch Φ hΦ
  obtain ⟨h1, h2, -⟩ := dom_sum hB hp hDom f φ hφ hφ
  exact ⟨h1, h2⟩
end PositivityTheory.ThKEst
