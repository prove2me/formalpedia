-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.gap_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:38.917522+00:00
-- url     : https://prove2.me/submissions/46de4708-7ebc-49e1-843b-2d23571e8afa

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Theorems.hex_43.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_lamT_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hlam : StrictAnti lam)
    (hgap : GapAtLeast ε lam h) (t : ℕ) : GapAtLeast ε (lamT lam t) (h + t) := by
  intro a b hab
  have hne : a ≠ b := fun e => hab (by rw [e])
  have hg := hgap a b hab
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [lamT_sub]
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have hl := hlam h1
    have hab' : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast (show (a : ℕ) + 1 ≤ b from h1)
    rw [abs_of_pos (sub_pos.mpr hl)] at hg
    exact le_abs.mpr (Or.inl (by nlinarith))
  · have hl := hlam h1
    have hab' : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast (show (b : ℕ) + 1 ≤ a from h1)
    rw [abs_of_neg (sub_neg.mpr hl)] at hg
    exact le_abs.mpr (Or.inr (by nlinarith))
end ReciprocityTheory.ChartRestriction.DS
