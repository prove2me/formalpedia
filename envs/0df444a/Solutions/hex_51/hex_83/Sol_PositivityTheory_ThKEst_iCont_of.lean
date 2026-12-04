-- Prove2me | solution 1 for PositivityTheory.ThKEst.iCont_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:19.119387+00:00
-- url     : https://prove2.me/submissions/2d6e706b-c05a-439b-89b2-afe5fcfc3bbe

import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_76.hex_ac.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IContOf
import Theorems.hex_fd.hex_d7.Thm_PositivityTheory_ThKEst_dom_continuous
import Theorems.hex_dd.hex_ea.Thm_PositivityTheory_ThKEst_dom_of_domSoU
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
theorem _root_.solution (hB : ThetaBasic) (hT : GrpTop) (hE : EpsOf) (hW : DomWeil) (hS : DomSoU) (hF : SoFin) :
    PositivityTheory.ThKF.ICont := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp
  refine ⟨fun hw Φ hΦ => ?_, fun _ Φ hΦ => ?_⟩
  · obtain ⟨m, f, φ, hφ, rfl⟩ := (hF F E σ B n d X W M χX χW om r s r' s' hp).2.1 Φ hΦ
    have hd := hW F E σ B n d X W M χX χW om r s r' s' hp hw
    rw [show M.I om (∑ i, pureA F (f i) (φ i)) = _ from funext (dom_sum hB hp hd f φ hφ hφ).2.2]
    exact continuous_finset_sum _ fun i _ => dom_continuous hB hT hE hp hd (hφ i) (hφ i) (f i)
  · obtain ⟨m, f, φ, hφ, rfl⟩ := (hF F E σ B n d X W M χX χW om r s r' s' hp).1 Φ hΦ
    have hd := dom_of_domSoU hS hp
    rw [show M.I om (∑ i, pureA F (f i) (φ i)) = _ from funext (dom_sum hB hp hd f φ hφ fun i => (hφ i).1).2.2]
    exact continuous_finset_sum _ fun i _ => dom_continuous hB hT hE hp hd (hφ i) (hφ i).1 (f i)
end PositivityTheory.ThKEst
