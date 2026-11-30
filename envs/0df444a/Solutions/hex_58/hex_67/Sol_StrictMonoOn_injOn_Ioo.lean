-- Prove2me | solution 1 for StrictMonoOn.injOn_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:28:14.678396+00:00
-- url     : https://prove2.me/submissions/4dc220f8-b815-485b-86e2-54e49876aec1

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
namespace StrictMonoOn
theorem _root_.solution {α : Type u_1} {β : Type u_2} {f : α → β}
  [LinearOrder α] [LinearOrder β] {a : α} {b : α} (h : StrictMonoOn f (Set.Icc a b)) :
  InjOn f (Set.Ioo a b) := by
      intro x hx y hy hf
      have hx' : x ∈ Set.Icc a b := by exact mem_Icc_of_Ioo hx
      have hy' : y ∈ Set.Icc a b := by exact mem_Icc_of_Ioo hy
      by_cases hxy : x < y
      · have : f x < f y := by
          exact h hx' hy' (hxy)
        exfalso
        rw [hf] at this
        exact (lt_self_iff_false (f y)).mp this
      · by_cases hyx : y < x
        · have : f y < f x := by
            exact h hy' hx' hyx
          exfalso
          rw [hf] at this
          exact (lt_self_iff_false (f y)).mp this
        · have hyx' : x ≤ y := le_of_not_gt hyx
          have hxy' : y ≤ x := le_of_not_gt hxy
          apply le_antisymm
          assumption
          assumption
end StrictMonoOn
