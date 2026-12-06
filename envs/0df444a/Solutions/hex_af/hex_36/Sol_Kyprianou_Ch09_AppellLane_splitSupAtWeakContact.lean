-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.splitSupAtWeakContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:32:23.499186+00:00
-- url     : https://prove2.me/submissions/e3f93860-ad09-4e06-a537-f48e42ad0314

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Filter Set
open scoped NNReal Topology

/-- Once a level has been attained for the first time, all prior values can
be omitted from the running maximum. The remaining maximum is the attained
state plus the supremum of the shifted increments. -/
theorem solution (f : ℝ≥0 → ℝ) (a : ℝ) (t r : ℝ≥0)
    (hcontact : a ≤ f t) (hbefore : ∀ u : ℝ≥0, u < t → f u < a)
    (hbdd : BddAbove (f '' Iic (t + r))) :
    sSup (f '' Iic (t + r)) =
      f t + sSup ((fun u => f (t + u) - f t) '' Iic r) := by
  let S : Set ℝ := f '' Iic (t + r)
  let R : Set ℝ := (fun u => f (t + u) - f t) '' Iic r
  have hS0 : f t ∈ S := ⟨t, (show t ≤ t + r from le_add_of_nonneg_right zero_le), rfl⟩
  have hR0 : 0 ∈ R := ⟨0, (show 0 ≤ r from zero_le), by simp⟩
  have hRbdd : BddAbove R := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m - f t, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right (hm ⟨t + u, (show t + u ≤ t + r from add_le_add_right hu t), rfl⟩) _
  change sSup S = f t + sSup R
  apply le_antisymm
  · apply csSup_le ⟨f t, hS0⟩
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : u < t
    · have hsup0 : 0 ≤ sSup R := le_csSup hRbdd hR0
      exact (hbefore u h).le.trans (hcontact.trans (le_add_of_nonneg_right hsup0))
    · have htu : t ≤ u := not_lt.mp h
      have hum : u - t ≤ r := (tsub_le_iff_right).2 (by simpa [add_comm] using hu)
      have hur : f u - f t ≤ sSup R := le_csSup hRbdd
        ⟨u - t, hum, by change f (t + (u - t)) - f t = f u - f t; rw [add_tsub_cancel_of_le htu]⟩
      exact (sub_le_iff_le_add).mp hur |>.trans_eq (add_comm _ _)
  · apply (le_sub_iff_add_le').mp
    apply csSup_le ⟨0, hR0⟩
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right (le_csSup hbdd ⟨t + u, (show t + u ≤ t + r from add_le_add_right hu t), rfl⟩) _
