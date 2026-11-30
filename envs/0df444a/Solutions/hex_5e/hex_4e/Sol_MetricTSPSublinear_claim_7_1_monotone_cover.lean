-- Prove2me | solution 1 for MetricTSPSublinear.claim_7_1_monotone_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:34.654051+00:00
-- url     : https://prove2.me/submissions/de8cb0eb-4077-4065-a247-0a024444f3c2

import Mathlib

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) {ι Seg : Type} [Fintype Seg] [DecidableEq Seg]
    (σ : ℝ) (hσ : 0 < σ) (frag : Fin n → ι) (path : Fin n → List Seg) (y : Seg → ℝ) (e f : Seg)
    (hanc : ∀ u (i : Fin (path u).length), (path u).get i = f →
      ∃ i' : Fin (path u).length, i < i' ∧ (path u).get i' = e)
    (hcover : ∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y ((path u).get i) + y ((path v).get j))
    (hlt : y e < y f) :
    (∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ →
        1 ≤ y (Equiv.swap e f ((path u).get i)) + y (Equiv.swap e f ((path v).get j))) ∧
    ∑ s, y (Equiv.swap e f s) = ∑ s, y s := by
  refine ⟨?_, Equiv.sum_comp (Equiv.swap e f) y⟩
  -- moving a segment from f up to its ancestor e only enlarges the index, so conflicts persist
  have lift : ∀ u (i : Fin (path u).length), ∃ i' : Fin (path u).length, (i : ℝ) ≤ i' ∧
      (path u).get i' = (if (path u).get i = f then e else (path u).get i) := by
    intro u i
    by_cases h : (path u).get i = f
    · obtain ⟨i', hlt', he⟩ := hanc u i h
      exact ⟨i', by exact_mod_cast hlt'.le, by rw [if_pos h]; exact he⟩
    · exact ⟨i, le_rfl, by rw [if_neg h]⟩
  intro u v huv i j hd
  set a := (path u).get i with ha
  set b := (path v).get j with hb
  obtain ⟨i', hi', hai⟩ := lift u i
  obtain ⟨j', hj', hbj⟩ := lift v j
  have hd' : d u v < ((i' : ℝ) + 1 + ((j' : ℝ) + 1)) * σ := by nlinarith
  have hc := hcover u v huv i' j' hd'
  rw [← ha] at hai
  rw [← hb] at hbj
  have hc := hcover u v huv i' j' hd'
  rw [hai, hbj] at hc
  -- the swapped value dominates the "lifted" value, except at e where it equals y f > y e
  have key : ∀ s : Seg, y (if s = f then e else s) ≤ y (Equiv.swap e f s) := by
    intro s
    by_cases hse : s = e
    · subst hse
      by_cases hsf : s = f
      · subst hsf; simp
      · rw [if_neg hsf, Equiv.swap_apply_left]; exact hlt.le
    · by_cases hsf : s = f
      · rw [if_pos hsf, hsf, Equiv.swap_apply_right]
      · rw [if_neg hsf, Equiv.swap_apply_of_ne_of_ne hse hsf]
  linarith [key a, key b]
