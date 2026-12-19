-- Prove2me | solution 1 for PriorAgnosticAgg.minimax_CI_BO
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:46.247313+00:00
-- url     : https://prove2.me/submissions/c9d55fd5-9e72-42cb-adbd-a04f2adb57e5

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Theorems.hex_36.hex_e5.Thm_PriorAgnosticAgg_known01_CI_BO_lower_bound
import Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem minimax_CI_BO :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by
  have lower : ∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered) := by
    intro f
    refine le_trans (known01_CI_BO_lower_bound.{u} f) ?_
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
      (_ : J.IsCI ∧ J.IsBlackwellOrdered) => ((regret f J : ℝ) : EReal)) I ⟨hI.1, hI.2.1⟩
  refine ⟨lower, le_antisymm ?_ (lower fPre)⟩
  refine le_trans ?_ RegBO_fPre_le.{u}
  unfold RegBO Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
    (_ : J.IsBlackwellOrdered) => ((regret fPre J : ℝ) : EReal)) I hI.2

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) :=
  PriorAgnosticAgg.minimax_CI_BO
