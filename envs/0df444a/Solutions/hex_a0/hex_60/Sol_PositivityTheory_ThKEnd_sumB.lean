-- Prove2me | solution 1 for PositivityTheory.ThKEnd.sumB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:28.28291+00:00
-- url     : https://prove2.me/submissions/be53545e-8c8d-4044-be46-64f42a2d0eb8

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_f8.hex_e5.Thm_PositivityTheory_ThKEnd_pure_right
import Theorems.hex_6d.hex_18.Thm_PositivityTheory_ThKEnd_zero_of_right
import Theorems.hex_8d.hex_60.Thm_PositivityTheory_ThKEnd_baseB
import Theorems.hex_0b.hex_43.Thm_PositivityTheory_ThKEnd_stepB
import Theorems.hex_cd.hex_9c.Thm_PositivityTheory_ThKEnd_pure_reS
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKEnd
theorem _root_.solution (L : Leaves) (hB : TowerB) (B : Base F E) (X : Chars F E) (p : ℕ) : ∀ (a a' : ℕ) (G : Geo σ a a') om om',
    IsTriple B G X om om' → G.p = p → 1 ≤ G.q → ∀ f ∈ Sig B G om om', Pure G.W X.α ((a' : ℝ) / 2) f → f = 0 := by
  induction p with
  | zero =>
    intro a a' G om om' hT hp hq f hf hP
    obtain ⟨b, rfl⟩ : ∃ b, a' = b + 2 := ⟨a' - 2, by have := hT.geo.aBig; omega⟩
    obtain ⟨V, V', W, hT', G₁, H, H', hC, om₁, om₁', hT₁⟩ := hB F E σ B a b G X om om' hT hq
    obtain ⟨h₀, hh⟩ := L.sigRe F E σ B a _ G X om om' hT V V' W hT'
    exact zero_of_right (baseB (G := reG G V V' W) L hT' hp hq hC.hH' hT₁.geo.hW (hh f hf) (pure_reS (pure_right hP h₀)))
  | succ p ih =>
    intro a a' G om om' hT hp hq f hf hP
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by have := hT.geo.aBig; have := hT.geo.lt; omega⟩
    obtain ⟨V, V', W, hT', G₁, H, H', hC, om₁, om₁', hT₁⟩ := L.towerCodimensionTwo F E σ B b a' G X om om' hT (by omega)
    obtain ⟨h₀, hh⟩ := L.sigRe F E σ B _ a' G X om om' hT V V' W hT'
    have e1 : G₁.p + 1 = G.p := hC.ep
    have e2 : G₁.q = G.q := hC.eq
    exact zero_of_right (stepB (G := reG G V V' W) L hT' hT₁ hC hq
      (ih b a' G₁ om₁ om₁' hT₁ (by omega) (by omega)) (hh f hf) (pure_reS (pure_right hP h₀)))
end PositivityTheory.ThKEnd
