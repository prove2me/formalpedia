-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Comp.polStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:04:07.161066+00:00
-- url     : https://prove2.me/submissions/98d944b9-40e2-417b-9e58-643896814964

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_c2.hex_e5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_AlphaZeroOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_20.hex_42.Thm_PositivityTheory_ThKG_polMatch_mem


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
theorem _root_.solution (hR : KReal) (hF : KFin) (hM : MatchEx) (hS : MatchStab) : PolStab := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT k hk
  obtain ⟨R, hR⟩ := hR F E σ B a a' G X om om' hT
  obtain ⟨Rf, hF⟩ := hF F E σ B a a' G X om om' hT
  have hm : IsMatched B G X om om' R Rf := ⟨hT, hR, hF⟩
  obtain ⟨m1, m2, -⟩ := hM F E σ B a a' G X om om' R Rf hm
  refine ⟨fun Φ hΦ => ?_, fun Φ' hΦ' => ?_⟩
  · obtain ⟨Φ', h1, h2⟩ := m1 Φ hΦ
    exact (polMatch_mem (hS F E σ B a a' G X om om' R Rf hm k hk Φ Φ' h1 h2).2).1
  · obtain ⟨Φ, h2⟩ := m2 Φ' hΦ'.1
    obtain ⟨h3, h4⟩ := hS F E σ B a a' G X om om' R Rf hm k hk Φ Φ' hΦ'.2 h2
    exact ⟨(polMatch_mem h4).2, h3⟩
end PositivityTheory.ThKEnd.Comp
