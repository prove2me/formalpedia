-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_dsum_swap_6f36eb30c431
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:49.478147+00:00
-- url     : https://prove2.me/submissions/c66c1300-45d6-4ed0-9d39-8758409320a9

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
theorem _root_.solution (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k), f k j =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k), f j k := by
  have h : ∀ g : ℕ → ℕ → ℝ, ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k), g k j =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), if k + j < n then g k j else 0 := by
    intro g
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [mem_range, mem_filter]
    omega
  rw [h f, h (fun k j => f j k), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.add_comm j k]
end GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
