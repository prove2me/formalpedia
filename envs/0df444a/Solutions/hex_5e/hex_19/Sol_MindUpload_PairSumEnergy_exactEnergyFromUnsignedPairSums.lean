-- Prove2me | solution 1 for MindUpload.PairSumEnergy.exactEnergyFromUnsignedPairSums
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T21:03:43.991886+00:00
-- url     : https://prove2.me/submissions/b08e2b67-cd89-428b-aa88-9a99987cb6cb

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution (a b c E : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ x y z : ℝ, |x+y|=a ∧ |y+z|=b ∧ |z+x|=c ∧ x^2+y^2+z^2=E) ↔
    let K := 4*(a^2+b^2+c^2)-4*E
    K=(a+b+c)^2 ∨ K=(-a+b+c)^2 ∨ K=(a-b+c)^2 ∨ K=(a+b-c)^2 := by
  dsimp only
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, hE⟩
    have ka : a ^ 2 = (x + y) ^ 2 := by rw [← h1, sq_abs]
    have kb : b ^ 2 = (y + z) ^ 2 := by rw [← h2, sq_abs]
    have kc : c ^ 2 = (z + x) ^ 2 := by rw [← h3, sq_abs]
    have key : 4 * (a ^ 2 + b ^ 2 + c ^ 2) - 4 * E = ((x + y) + (y + z) + (z + x)) ^ 2 := by
      rw [← hE, ka, kb, kc]; ring
    rw [key]
    rcases (abs_eq ha).1 h1 with e1 | e1 <;> rcases (abs_eq hb).1 h2 with e2 | e2 <;>
      rcases (abs_eq hc).1 h3 with e3 | e3 <;> rw [e1, e2, e3] <;>
      first | (left; ring1) | (right; left; ring1) | (right; right; left; ring1) | (right; right; right; ring1)
  · intro hK
    rcases hK with hK | hK | hK | hK
    · refine ⟨(a - b + c) / 2, (a + b - c) / 2, (-a + b + c) / 2, ?_, ?_, ?_, ?_⟩
      · rw [show (a - b + c) / 2 + (a + b - c) / 2 = a by ring, abs_of_nonneg ha]
      · rw [show (a + b - c) / 2 + (-a + b + c) / 2 = b by ring, abs_of_nonneg hb]
      · rw [show (-a + b + c) / 2 + (a - b + c) / 2 = c by ring, abs_of_nonneg hc]
      · nlinarith [hK]
    · refine ⟨(-a - b + c) / 2, (-a + b - c) / 2, (a + b + c) / 2, ?_, ?_, ?_, ?_⟩
      · rw [show (-a - b + c) / 2 + (-a + b - c) / 2 = -a by ring, abs_neg, abs_of_nonneg ha]
      · rw [show (-a + b - c) / 2 + (a + b + c) / 2 = b by ring, abs_of_nonneg hb]
      · rw [show (a + b + c) / 2 + (-a - b + c) / 2 = c by ring, abs_of_nonneg hc]
      · nlinarith [hK]
    · refine ⟨(a + b + c) / 2, (a - b - c) / 2, (-a - b + c) / 2, ?_, ?_, ?_, ?_⟩
      · rw [show (a + b + c) / 2 + (a - b - c) / 2 = a by ring, abs_of_nonneg ha]
      · rw [show (a - b - c) / 2 + (-a - b + c) / 2 = -b by ring, abs_neg, abs_of_nonneg hb]
      · rw [show (-a - b + c) / 2 + (a + b + c) / 2 = c by ring, abs_of_nonneg hc]
      · nlinarith [hK]
    · refine ⟨(a - b - c) / 2, (a + b + c) / 2, (-a + b - c) / 2, ?_, ?_, ?_, ?_⟩
      · rw [show (a - b - c) / 2 + (a + b + c) / 2 = a by ring, abs_of_nonneg ha]
      · rw [show (a + b + c) / 2 + (-a + b - c) / 2 = b by ring, abs_of_nonneg hb]
      · rw [show (-a + b - c) / 2 + (a - b - c) / 2 = -c by ring, abs_neg, abs_of_nonneg hc]
      · nlinarith [hK]


