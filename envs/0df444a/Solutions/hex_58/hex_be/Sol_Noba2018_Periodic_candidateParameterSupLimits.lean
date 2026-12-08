-- Prove2me | solution 1 for Noba2018.Periodic.candidateParameterSupLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:10.588013+00:00
-- url     : https://prove2.me/submissions/1c71b062-cbea-4018-b21a-4c2b95a2bf9c

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Barrier-supremum parameter arguments: monotonicity requires only persistence
of the nonnegative sign, not monotonicity of the unnormalised score. -/
theorem solution (h : ℝ → ℝ → ℝ) (c : ℝ)
    (hbound : ∀ r > 0, ∀ x ∈ insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h r x}, x ≤ c)
    (hmono : ∀ x > 0, ∀ r > 0, ∀ s ≥ r, 0 ≤ h r x → 0 ≤ h s x)
    (hlarge : ∀ x, 0 < x → x < c → ∀ᶠ r in atTop, 0 ≤ h r x)
    (hsmall : ∀ x > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), h r x < 0)
    (hinterval : ∀ r > 0, ∀ x > 0, x < sSup (insert 0 {y : ℝ | 0 < y ∧ 0 ≤ h r y}) →
      0 ≤ h r x) :
    let b := fun r => sSup (insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h r x})
    MonotoneOn b (Ioi 0) ∧ Tendsto b atTop (𝓝 c) ∧ Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S (r : ℝ) : Set ℝ := insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h r x}
  let b := fun r => sSup (S r)
  change MonotoneOn b (Ioi 0) ∧ Tendsto b atTop (𝓝 c) ∧ Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0)
  have hB (r : ℝ) (hr : 0 < r) : BddAbove (S r) := ⟨c,hbound r hr⟩
  have hb0 (r : ℝ) (hr : 0 < r) : 0 ≤ b r := le_csSup (hB r hr) (mem_insert 0 _)
  have hbc (r : ℝ) (hr : 0 < r) : b r ≤ c := csSup_le ⟨0,mem_insert 0 _⟩ (hbound r hr)
  have hc : 0 ≤ c := (hb0 1 zero_lt_one).trans (hbc 1 zero_lt_one)
  refine ⟨?_,?_,?_⟩
  · intro r hr s hs hrs
    apply csSup_le ⟨0,mem_insert 0 _⟩
    rintro x (rfl | ⟨hx,hh⟩)
    · exact hb0 s hs
    · exact le_csSup (hB s hs) (Or.inr ⟨hx,hmono x hx r hr s hrs hh⟩)
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      by_cases ha0 : a < 0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact ha0.trans_le (hb0 r hr)
      · let x := (a+c)/2
        have hx : 0 < x := by dsimp [x]; linarith
        have hxc : x < c := by dsimp [x]; linarith
        have hax : a < x := by dsimp [x]; linarith
        filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge x hx hxc] with r hr hx'
        exact hax.trans_le (le_csSup (hB r hr) (Or.inr ⟨hx,hx'⟩))
    · intro a ha
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (hbc r hr).trans_lt ha
  · have hrp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hrp] with r hr
      exact ha.trans_le (hb0 r hr)
    · intro a ha
      have hx : 0 < a/2 := by linarith
      filter_upwards [hrp, hsmall (a/2) hx] with r hr hh
      have hv : b r ≤ a/2 := le_of_not_gt (fun hz => (not_le_of_gt hh) (hinterval r hr _ hx hz))
      exact hv.trans_lt (by linarith)

#print axioms solution
