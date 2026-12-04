-- Prove2me | solution 1 for PositivityTheory.ThKEnd.comp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:21.301665+00:00
-- url     : https://prove2.me/submissions/c4e70f79-2fd8-41ff-ab77-81890a5f8e79

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKEnd
theorem _root_.solution (hI : Iwa) {B : Base F E} {i₀ i₁ r s : ℕ} (hB : B.IsGood σ) (hW : W.IsSkew σ B r s)
    (hH : H'.IsAdapted σ B W W₁ i₀ i₁) {χ : Chr F E} {z : ℝ} {T : UA σ W.J → ℂ} (hT : HasLaw W₁ H' χ z T)
    (hN : ∀ u ∈ unip σ W H', ∀ h, T (u * h) = T h)
    (h0 : ∀ (h₁ : UA σ W₁.J) l, IsLevi H' 1 h₁ l → ∀ k ∈ FinK σ B W, T (l * k) = 0) : T = 0 := by
  funext x
  obtain ⟨u, hu, t, m, h₁, l, k, hk, hm, hl, rfl⟩ := (hI F E σ B d d₁ W W₁ H' i₀ i₁ r s hB hW hH).2 x
  rw [hN u hu, hT t m hm, h0 h₁ l hl k hk, mul_zero, Pi.zero_apply]
end PositivityTheory.ThKEnd
