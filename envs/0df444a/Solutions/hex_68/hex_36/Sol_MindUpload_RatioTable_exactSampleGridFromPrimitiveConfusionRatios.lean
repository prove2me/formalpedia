-- Prove2me | solution 1 for MindUpload.RatioTable.exactSampleGridFromPrimitiveConfusionRatios
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:11:07.980265+00:00
-- url     : https://prove2.me/submissions/33aff3ad-1b09-46f8-ad12-e2fb451d5dbf

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution
    (a b c d N : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hN : 0 < N)
    (hPrim : ∃ i j k l : ℤ, i*a+j*b+k*c+l*d=1) :
    (∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      A+B+C+D=N ∧ a*B=b*A ∧ a*C=c*A ∧ b*D=d*B) ↔ a+b+c+d ∣ N := by
  constructor
  · rintro ⟨A, B, C, D, hA, hB, hC, hD, hs, h1, h2, h3⟩
    obtain ⟨i, j, k, l, he⟩ := hPrim
    have h4 : d*A = a*D := by
      apply mul_left_cancel₀ hb.ne'
      rw [show b*(d*A) = d*(b*A) by ring, ← h1, show d*(a*B) = a*(d*B) by ring, ← h3]; ring
    obtain ⟨m, hAm⟩ : ∃ m, A = a*m := ⟨i*A+j*B+k*C+l*D, by
      calc A = A*(i*a+j*b+k*c+l*d) := by rw [he]; ring
        _ = i*(a*A) + j*(b*A) + k*(c*A) + l*(d*A) := by ring
        _ = a*(i*A+j*B+k*C+l*D) := by rw [← h1, ← h2, h4]; ring⟩
    have hBm : B = b*m := mul_left_cancel₀ ha.ne' (by rw [h1, hAm]; ring)
    have hCm : C = c*m := mul_left_cancel₀ ha.ne' (by rw [h2, hAm]; ring)
    have hDm : D = d*m := mul_left_cancel₀ ha.ne' (by rw [← h4, hAm]; ring)
    exact ⟨m, by rw [← hs, hAm, hBm, hCm, hDm]; ring⟩
  · rintro ⟨m, hm⟩
    have hm0 : 0 < m := by
      rcases lt_or_ge 0 m with h | h
      · exact h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+b+c+d by linarith) h]
    exact ⟨a*m, b*m, c*m, d*m, mul_pos ha hm0, mul_pos hb hm0, mul_pos hc hm0, mul_pos hd hm0,
      by rw [hm]; ring, by ring, by ring, by ring⟩


