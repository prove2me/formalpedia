-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingNestedMaskLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:00:02.342277+00:00
-- url     : https://prove2.me/submissions/18a0ac52-a27f-4267-8897-f44fa0f0e1d2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (S : ℝ → Prop) (hS : ∀ a b : ℝ, a ≤ b → S b → S a)
    (t v : ℝ) (hv : 0 < v) :
    ∀ᶠ n in atTop, S (t-v*h n) ↔ ∀ s < t, S s := by
  by_cases H : ∀ s < t, S s
  · exact Eventually.of_forall (fun n => ⟨fun _ => H,fun _ => H _ (sub_lt_self _ (mul_pos hv (hh n)))⟩)
  · push_neg at H
    rcases H with ⟨s,hst,hs⟩
    have Hlim : Tendsto (fun n => t-v*h n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds.sub (hlim.const_mul v) :
        Tendsto (fun n => t-v*h n) atTop (𝓝 (t-v*0)))
    filter_upwards [Hlim.eventually (Ioi_mem_nhds hst)] with n hn
    refine ⟨fun ht s' hs' => False.elim (hs (hS s _ (le_of_lt hn) ht)),fun ht => False.elim (hs (ht s hst))⟩
