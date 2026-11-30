-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.st_byPartsSymm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T14:03:13.155819+00:00
-- url     : https://prove2.me/submissions/7e70d2cc-eb8a-42e6-b5ad-fa1cf76d2b09

import Definitions.hex_36.hex_71.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesB
import Definitions.hex_79.hex_88.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesC
import Theorems.hex_58.hex_01.Thm_ReciprocityTheory_AnForm_M_st_symm_piece
import Theorems.hex_15.hex_66.Thm_ReciprocityTheory_AnForm_M_st_exists_good_partition
import Theorems.hex_82.hex_8b.Thm_ReciprocityTheory_AnForm_M_st_isPotential_cons
import Theorems.hex_0f.hex_ac.Thm_ReciprocityTheory_AnForm_M_st_mInt_cons_finset_sum
import Theorems.hex_65.hex_87.Thm_ReciprocityTheory_AnForm_M_st_mInt_finset_sum
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
import Theorems.hex_04.hex_0b.Thm_ReciprocityTheory_AnForm_M_st_smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas Filter Topology Set
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.M
theorem _root_.solution (hP : ReciprocityTheory.AnForm.A.PartsStatement) : ByPartsSymmStatement := by
  intro e X _ _ _ A v w hv hw Φ hΦ
  obtain ⟨M, θ, G, j, x0, hθs, -, hθ1, hθG, hGo, hGs, hGU⟩ := st_exists_good_partition A Φ
  have hsum : (fun x => ∑ m, θ m x * v x) = v := by
    funext x
    rw [← Finset.sum_mul, hθ1, one_mul]
  have hL := st_mInt_finset_sum A _ (st_isPotential_cons A hw hΦ) Finset.univ
    (fun m x => θ m x * v x) (fun m => st_smooth_continuous A (st_smooth_mul A (hθs m) hv))
  have hR := st_mInt_cons_finset_sum A Φ hΦ Finset.univ (fun m x => θ m x * v x)
    (fun m => st_smooth_mul A (hθs m) hv) w (st_smooth_continuous A hw)
  rw [hsum] at hL hR
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact st_symm_piece A Φ hΦ (j m) (G m) (hGo m) (hGs m) (x0 m) (hGU m) hP w _ hw
    (st_smooth_mul A (hθs m) hv) ((tsupport_mul_subset_left).trans (hθG m))
end ReciprocityTheory.AnForm.M
