-- Prove2me | solution 1 for RootFieldNumerics.A1.levi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:07:05.479267+00:00
-- url     : https://prove2.me/submissions/4972a139-3431-4757-be69-592a86e33a58

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_e5.hex_42.Thm_RootFieldNumerics_A1_levi_const
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution {ι σ : Type} [Fintype ι] (s : Finset σ) (c : σ → ℝ) (f : σ → (ι → ℂ) → ℝ) {z : ι → ℂ}
    (hf : ∀ a, ContDiffAt ℝ 2 (f a) z) (w : ι → ℂ) :
    levi (fun y => ∑ a ∈ s, c a * f a y) z w = ∑ a ∈ s, c a * levi (f a) z w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levi_const]
  | insert a s ha ih =>
    have h1 : ContDiffAt ℝ 2 (fun y => ∑ a ∈ s, c a * f a y) z :=
      ContDiffAt.sum fun a _ => contDiffAt_const.mul (hf a)
    have h := levi_add_smul (c a) h1 (hf a) w
    simp only [Finset.sum_insert ha]
    rw [← ih, add_comm (c a * _), ← h]
    simp only [add_comm]
end RootFieldNumerics.A1
