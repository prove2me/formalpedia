-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Comp.split_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:00.226678+00:00
-- url     : https://prove2.me/submissions/678d37f6-dd09-459a-95ac-8db8ad7b53da

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_c2.hex_e5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_AlphaZeroOf
import Theorems.hex_78.hex_47.Thm_PositivityTheory_ThKEnd_I_trans
import Theorems.hex_21.hex_8e.Thm_PositivityTheory_ThKEnd_hasLaw_right
import Theorems.hex_a8.hex_e3.Thm_PositivityTheory_ThKEnd_isCT_right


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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKEst
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}
namespace PositivityTheory.ThKEnd.Comp
theorem _root_.solution {Φ Φ' fa fb} (h : Split2 W₁ H' X (G.M.I om Φ - G.M'.I om' Φ') fa fb) (k : UA σ G.W.J) :
    Split2 W₁ H' X (G.M.I om (om (1, k) Φ) - G.M'.I om' (om' (1, k) Φ')) (fun x => fa (x * k)) fun x => fb (x * k) := by
  rw [I_trans, I_trans]
  exact ⟨isCT_right h.1 k, hasLaw_right h.2.1 k, hasLaw_right h.2.2 k⟩
end PositivityTheory.ThKEnd.Comp
