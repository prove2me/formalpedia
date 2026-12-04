-- Prove2me | solution 1 for PositivityTheory.ThKEst.kDecay_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:04:08.081379+00:00
-- url     : https://prove2.me/submissions/96874854-2be8-4ac0-b355-0818db7b6aea

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Theorems.hex_7f.hex_b1.Thm_PositivityTheory_ThKEst_dom_sum
import Theorems.hex_dd.hex_ea.Thm_PositivityTheory_ThKEst_dom_of_domSoU
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (hB : ThetaBasic) (hT : TriplePair) (hW : WeilConv) (hS : SoDecay) (hD : DomSoU) (hF : SoFin) : KDecay := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT3
  obtain ⟨hp1, hp2, hdim⟩ := hT F E σ B a a' G X om om' hT3
  have hW1 := hW F E σ B a (a + a') G.V G.W G.M X.β (X.β / X.α) om _ _ _ _ hp1 (Or.inl hdim)
  refine ⟨fun Φ hΦ => (hW1.1 Φ hΦ).1, fun Φ' hΦ' => ?_⟩
  obtain ⟨hSo, -, -, -⟩ := hF F E σ B a' (a + a') G.V' G.W G.M' X.α (X.α / X.β) om' _ _ _ _ hp2
  obtain ⟨m, f, φ, hφ, rfl⟩ := hSo Φ' hΦ'
  obtain ⟨hconv, ⟨C, k, hb⟩, -⟩ := dom_sum hB hp2 (dom_of_domSoU hD hp2) f φ hφ (fun i => (hφ i).1)
  refine ⟨fun N => hS F E σ B a' (a + a') G.V' G.W G.M' X.α (X.α / X.β) om' _ _ _ _ hp2 _ hΦ' N, hconv,
    C, k, fun h => ?_⟩
  exact (norm_integral_le_integral_norm _).trans (hb h)
end PositivityTheory.ThKEst
