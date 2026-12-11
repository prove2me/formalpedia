-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm13_stam_from_contraction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:48.33028+00:00
-- url     : https://prove2.me/submissions/bbca0f96-4a0d-4f74-b31d-94eb63335edf


theorem solution (PhiR PhiP PhiQ N : Int)
    (hR : 0 < PhiR) (hP : 0 < PhiP) (hQ : 0 < PhiQ)
    (hContr : N ≤ PhiR)
    (hCS : PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ)) ≤ N * (PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ)) :
    PhiR * (PhiP + PhiQ) ≤ PhiP * PhiQ := by
  have hpq : 0 ≤ PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ := by
    have := Int.mul_pos (Int.mul_pos hQ hQ) hP; have := Int.mul_pos (Int.mul_pos hP hP) hQ; omega
  have h1 := Int.mul_le_mul_of_nonneg_right hContr hpq
  have ha : 0 < PhiR * (PhiP + PhiQ) := Int.mul_pos hR (by omega)
  have h2 : PhiR * (PhiP + PhiQ) * (PhiR * (PhiP + PhiQ)) ≤ PhiR * (PhiP + PhiQ) * (PhiP * PhiQ) := by
    have e1 : PhiR * (PhiP + PhiQ) * (PhiR * (PhiP + PhiQ)) = PhiR * PhiR * ((PhiP + PhiQ) * (PhiP + PhiQ)) := by grind
    have e2 : PhiR * (PhiP + PhiQ) * (PhiP * PhiQ) = PhiR * (PhiQ * PhiQ * PhiP + PhiP * PhiP * PhiQ) := by grind
    rw [e1, e2]; omega
  exact Int.le_of_mul_le_mul_left h2 ha
