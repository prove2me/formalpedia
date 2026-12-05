-- Prove2me | solution 1 for RelationalReciprocity.Dynamics.deviation_effort
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:11:21.033987+00:00
-- url     : https://prove2.me/submissions/a00c142e-2729-4c3e-af8c-c47e72abfb64

import Mathlib
import Definitions.hex_01.hex_ad.Def_RelationalReciprocity_Dynamics_Model

open RelationalReciprocity.Dynamics

theorem solution (P : RelationalReciprocity.Dynamics.Params)
    (hP : P.Standing) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ devEffort P w ∧
    (∀ e : ℝ, 0 ≤ e → e ≠ devEffort P w →
      -e ^ 3 / 3 + P.η * w * e * P.θ < -devEffort P w ^ 3 / 3 + P.η * w * devEffort P w * P.θ) ∧
    (∀ e : ℝ, 0 ≤ e → 0 ≤ bonus P e w) := by
  obtain ⟨hθ, hη, -⟩ := hP
  have hk : 0 ≤ P.η * w * P.θ := by positivity
  set r := Real.sqrt (P.η * w * P.θ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = P.η * w * P.θ := Real.sq_sqrt hk
  have key : ∀ e : ℝ, e ^ 3 / 3 - P.η * w * P.θ * e + 2 / 3 * r ^ 3 = (e - r) ^ 2 * (e + 2 * r) / 3 := by
    intro e; rw [← hrr]; ring
  refine ⟨hr0, ?_, ?_⟩
  · intro e he hne
    change e ≠ r at hne
    have hne' : e - r ≠ 0 := sub_ne_zero.mpr hne
    have h1 : 0 < (e - r) ^ 2 := by positivity
    have h2 : 0 < e + 2 * r := by
      rcases lt_or_eq_of_le hr0 with h | h
      · linarith
      · rcases lt_or_eq_of_le he with h' | h'
        · linarith
        · exact absurd (h'.symm.trans h) hne
    have h3 := key e
    have h4 : 0 < (e - r) ^ 2 * (e + 2 * r) := mul_pos h1 h2
    show -e ^ 3 / 3 + P.η * w * e * P.θ < -r ^ 3 / 3 + P.η * w * r * P.θ
    have : P.η * w * r * P.θ = r * r ^ 2 := by rw [hrr]; ring
    nlinarith
  · intro e he
    unfold bonus
    rw [← hr, key e]
    positivity
