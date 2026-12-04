-- Prove2me | solution 1 for extendedRightSlopeNonnegativeIffExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:09:24.447156+00:00
-- url     : https://prove2.me/submissions/b5474240-2360-43eb-b09d-6f47421e6f58

import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (f : ℝ → ℝ) (d : WithBot ℝ) (h0 : f 0 = 0)
    (hmon : MonotoneOn (fun x : ℝ => f x / x) (Ioi 0))
    (hd : Tendsto (fun theta : ℝ => (((f theta - f 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    0 ≤ d ↔ ∀ theta : ℝ, 0 ≤ theta → 0 ≤ f theta := by
  have ht : Tendsto (fun theta : ℝ => ((f theta / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d) := by simpa only [h0, sub_zero] using hd
  have hpos : ∀ᶠ theta : ℝ in nhdsWithin 0 (Ioi 0), 0 < theta := self_mem_nhdsWithin
  have hne : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · intro h θ hθ
    rcases hθ.eq_or_lt with e | hp
    · simp [← e,h0]
    by_contra! hn
    have hb : ((f θ/θ : ℝ) : WithBot ℝ) < d :=
      lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (div_neg_of_neg_of_pos hn hp)) h
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f θ/θ < f x/x := by
      filter_upwards [ht (eventually_gt_nhds hb)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    have hLt : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < θ :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)
    obtain ⟨x, hx, hxx, hxθ⟩ := (hpos.and (hh.and hLt)).exists
    exact (not_lt_of_ge (hmon hx hp hxθ.le)) hxx
  · intro h
    by_contra! hn
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f x/x < 0 := by
      filter_upwards [ht (eventually_lt_nhds hn)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    obtain ⟨x,hx,hxx⟩ := (hpos.and hh).exists
    exact (not_lt_of_ge (div_nonneg (h x hx.le) hx.le)) hxx
