-- Prove2me | solution 1 for QuantumChemotaxis.T27_symmetric_breaking_iff_A_gt_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:04:37.009859+00:00
-- url     : https://prove2.me/submissions/891aa14b-6c45-4886-9a39-9877cadf5469

theorem solution (A d : Int) (hA : 1 ≤ A) (hd : 0 ≤ d) :
    (0 < A * A - d * d) ↔ (d < A) := by
  have hfac : A * A - d * d = (A - d) * (A + d) := by
    simp only [Int.sub_mul, Int.mul_add]
    have ec : d * A = A * d := Int.mul_comm d A
    omega
  constructor
  · intro hpos
    rw [hfac] at hpos
    rcases Int.le_total A d with hle | hge
    · have h2 : 0 ≤ A + d := by omega
      have h3 : 0 ≤ (d - A) * (A + d) := Int.mul_nonneg (by omega) h2
      have hneg : -(d - A) = A - d := by omega
      have h4 : (A - d) * (A + d) = -((d - A) * (A + d)) := by
        rw [← Int.neg_mul, hneg]
      omega
    · match Int.decEq A d with
      | isFalse _ => omega
      | isTrue heq =>
        subst heq
        simp only [Int.sub_self, Int.zero_mul] at hpos
        omega
  · intro hlt
    rw [hfac]
    exact Int.mul_pos (by omega) (by omega)
