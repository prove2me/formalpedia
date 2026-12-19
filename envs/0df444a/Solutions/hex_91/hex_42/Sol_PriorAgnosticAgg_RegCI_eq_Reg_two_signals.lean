-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_eq_Reg_two_signals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:47.733926+00:00
-- url     : https://prove2.me/submissions/01778e11-ab7b-4a15-86d1-f92f787f1fd6

import Mathlib
import Theorems.hex_47.hex_db.Thm_PriorAgnosticAgg_lemma_3_3

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem RegCI_eq_Reg_two_signals (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) :
    RegCI.{u} f = Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) := by
  apply le_antisymm
  · unfold RegCI
    conv_lhs => unfold Reg
    refine iSup₂_le fun I hI => ?_
    have h1 : ((regret f I : ℝ) : EReal) ≤ Reg.{u} f (fun J => J.IsCI ∧ J.θ₁ = I.θ₁ ∧ J.θ₂ = I.θ₂) :=
      le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = I.θ₁ ∧ J.θ₂ = I.θ₂) =>
        ((regret f J : ℝ) : EReal)) I ⟨hI, rfl, rfl⟩
    refine h1.trans ((lemma_3_3.{u} f hf hfm I.θ₁ I.θ₂).trans ?_)
    unfold Reg
    exact iSup₂_le fun J hJ => le_iSup₂ (f := fun (K : Instance.{u}) (_ : K.IsCI ∧ K.TwoSignals) =>
      ((regret f K : ℝ) : EReal)) J ⟨hJ.1, hJ.2.2.2⟩
  · unfold RegCI Reg
    exact iSup₂_le fun J hJ => le_iSup₂ (f := fun (K : Instance.{u}) (_ : K.IsCI) =>
      ((regret f K : ℝ) : EReal)) J hJ.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) :
    RegCI.{u} f = Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) :=
  PriorAgnosticAgg.RegCI_eq_Reg_two_signals f hf hfm
