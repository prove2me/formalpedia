-- Prove2me | solution 1 for BN.truncated_sq_two_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:00.405582+00:00
-- url     : https://prove2.me/submissions/9bfa0141-928d-415c-a2a1-261c239d1c20

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_96.hex_a3.Thm_BN_unrestricted_sq_two_nonneg

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {a b t u : ℝ} (hab : a ≤ b) (htu : t ≤ u) :
    0 ≤ (max (t - a) 0) ^ 2 * (max (u - b) 0) ^ 2 -
      (max (u - a) 0) ^ 2 * (max (t - b) 0) ^ 2 := by
  rcases le_or_gt t a with hta | _hat
  · have htb : t ≤ b := hta.trans hab
    have hta0 : max (t - a) 0 = 0 := max_eq_right (sub_nonpos.mpr hta)
    have htb0 : max (t - b) 0 = 0 := max_eq_right (sub_nonpos.mpr htb)
    simp [hta0, htb0]
  · rcases le_or_gt t b with htb | hbt
    · rcases le_or_gt u b with hub | _hbu
      · have hub0 : max (u - b) 0 = 0 := max_eq_right (sub_nonpos.mpr hub)
        have htb0 : max (t - b) 0 = 0 := max_eq_right (sub_nonpos.mpr htb)
        simp [hub0, htb0]
      · have htb0 : max (t - b) 0 = 0 := max_eq_right (sub_nonpos.mpr htb)
        rw [htb0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hta' : max (t - a) 0 = t - a :=
        max_eq_left (sub_nonneg.mpr (hab.trans hbt.le))
      have hub' : max (u - b) 0 = u - b :=
        max_eq_left (sub_nonneg.mpr (hbt.le.trans htu))
      have hua' : max (u - a) 0 = u - a :=
        max_eq_left (sub_nonneg.mpr (hab.trans (hbt.le.trans htu)))
      have htb' : max (t - b) 0 = t - b :=
        max_eq_left (sub_nonneg.mpr hbt.le)
      rw [hta', hub', hua', htb']
      exact unrestricted_sq_two_nonneg hab hbt.le htu
end BN
