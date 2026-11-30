-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.gap_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:54:16.145029+00:00
-- url     : https://prove2.me/submissions/4c623e62-afd6-468f-8f88-7add1913ade1

import Definitions.hex_ac.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_FdDefs
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_9e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_ProdSubLtEqFactorial
import Theorems.hex_e8.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_G2_lamT_sub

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hlam : StrictAnti lam)
    (hgap : GapAtLeast ε lam h) (t : ℕ) : GapAtLeast ε (lamT lam t) (h + t) := by
  intro a b hab
  have hg := hgap a b hab
  have hne : a ≠ b := fun e => hab (by rw [e])
  have h3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hlam hlt
    have h2 : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (sub_pos.2 h1)] at hg
    rw [lamT_sub, abs_of_pos (by nlinarith)]
    nlinarith
  · have h1 := hlam hlt
    have h2 : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (sub_neg.2 h1)] at hg
    rw [lamT_sub, abs_of_neg (by nlinarith)]
    nlinarith
end ReciprocityTheory.ChartRestriction.DS.G2
