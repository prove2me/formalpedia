-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.Hpk_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:08:09.366591+00:00
-- url     : https://prove2.me/submissions/a04d58d0-6831-4909-9bb2-d1b08ba7d56b

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
import Theorems.hex_2c.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_sg_val_in
import Theorems.hex_b0.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_sg_val_out
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
theorem _root_.solution : Hpk k r = mono (sg k r) (et k r) := by
  funext i j
  unfold Hpk et mono; rw [of_apply]; beta_reduce
  by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
  · have hs := sg_val_in (k := k) (r := r) (i := j) hj
    rw [hs, if_pos hj]
    by_cases hij : i = j
    · subst hij
      rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hj.1, hj.2, rfl⟩, if_pos rfl]
    · rw [if_neg (by intro h; apply hij; apply Fin.ext; omega), if_neg (by intro h; apply hij; apply Fin.ext; omega),
        if_neg (by intro h; exact hij h.2.2), if_neg hij]
  · have hs := sg_val_out (k := k) (r := r) (i := j) hj
    rw [if_neg hj]
    by_cases hij : i = sg k r j
    · have hv : i.val = 2 * r + k - j.val := by rw [hij, hs]
      rw [if_pos hij]
      by_cases hir : i.val < r
      · rw [if_pos ⟨hir, by have := j.isLt; omega⟩]
      · rw [if_neg (by omega), if_pos ⟨by omega, by have := j.isLt; omega⟩]
    · have hv : i.val ≠ 2 * r + k - j.val := by intro h; apply hij; apply Fin.ext; rw [hs, h]
      rw [if_neg hij, if_neg (by omega), if_neg (by omega), if_neg (by intro h; apply hj; omega)]
end ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
