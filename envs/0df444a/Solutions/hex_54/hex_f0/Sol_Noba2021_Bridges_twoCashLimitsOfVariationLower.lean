-- Prove2me | solution 1 for Noba2021.Bridges.twoCashLimitsOfVariationLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:32.580104+00:00
-- url     : https://prove2.me/submissions/ecdaa64a-9498-4d4f-a1aa-a1d0b013e51e

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (Yn : ℕ → ℝ → ℝ) (S : Set ℝ)
    (L R : ℕ → ℝ) (l r : ℝ)
    (hY : ∀ t ∈ S, Tendsto (fun n => Yn n t) atTop (𝓝 (Y t)))
    (h0 : eVariationOn Y S = ENNReal.ofReal (l+r))
    (hV : ∀ n, eVariationOn (Yn n) S ≤ ENNReal.ofReal (L n+R n))
    (hL : ∀ n, 0 ≤ L n ∧ L n ≤ l) (hR : ∀ n, 0 ≤ R n ∧ R n ≤ r) :
    Tendsto L atTop (𝓝 l) ∧ Tendsto R atTop (𝓝 r) := by
  have hsum (b : ℝ) (hb : b < l+r) : ∀ᶠ n in atTop, b < L n+R n := by
    by_cases hn : b < 0
    · exact Eventually.of_forall (fun n => hn.trans_le (add_nonneg (hL n).1 (hR n).1))
    · have hp : ENNReal.ofReal b < eVariationOn Y S := by
        rw [h0]
        exact (ENNReal.ofReal_lt_ofReal_iff (((le_of_not_gt hn):0 ≤ b).trans_lt hb)).mpr hb
      have hh := eVariationOn.lowerSemicontinuous_aux (F := Yn) (p := atTop) hY hp
      exact hh.mono (fun n hn' => lt_of_not_ge (fun hb' =>
        (hn'.trans_le (hV n)).not_ge (ENNReal.ofReal_le_ofReal hb')))
  constructor
  · refine tendsto_order.mpr ⟨?_,fun b hb => Eventually.of_forall (fun n => (hL n).2.trans_lt hb)⟩
    intro b hb
    exact (hsum (b+r) (by linarith)).mono (fun n hn => by linarith [(hR n).2])
  · refine tendsto_order.mpr ⟨?_,fun b hb => Eventually.of_forall (fun n => (hR n).2.trans_lt hb)⟩
    intro b hb
    exact (hsum (l+b) (by linarith)).mono (fun n hn => by linarith [(hL n).2])
