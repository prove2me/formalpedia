-- Prove2me | solution 1 for PriorAgnosticAgg.theorem_3_4_two_signals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:53:02.6701+00:00
-- url     : https://prove2.me/submissions/5c5de509-7877-421a-95bd-08d15aacd250

import Mathlib
import Theorems.hex_0a.hex_cf.Thm_PriorAgnosticAgg_binRegret_yao_31_1326
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem theorem_3_4_two_signals (f : ℝ → ℝ → ℝ) :
    ((31 / 1326 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) := by
  have mono : ∀ a b : ℝ, Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = a ∧ I.θ₂ = b ∧ I.TwoSignals)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) := by
    intro a b
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
      (_ : J.IsCI ∧ J.TwoSignals) => ((regret f J : ℝ) : EReal)) I ⟨hI.1, hI.2.2.2⟩
  have h := binRegret_yao_31_1326 f
  have hA := binRegret_le_Reg_two.{u} f 0 (5/6) (by norm_num [IsStatePair]) (1/2) 0 (3/4) 0 (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB := binRegret_le_Reg_two.{u} f (1/6) 1 (by norm_num [IsStatePair]) (1/2) (1/4) 1 (1/4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (binRegret f 0 (5/6) (1/2) 0 (3/4) 0 (3/4))
      (binRegret f (1/6) 1 (1/2) (1/4) 1 (1/4) 1) with hle | hle
  · refine le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) (le_trans hB (mono _ _))
  · refine le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) (le_trans hA (mono _ _))

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) :
    ((31 / 1326 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) :=
  PriorAgnosticAgg.theorem_3_4_two_signals f
