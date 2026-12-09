-- Prove2me | solution 1 for DistanceMatrixSNFCore.three_block_d1_dvd_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:50:18.734465+00:00
-- url     : https://prove2.me/submissions/a859fb47-96fc-4227-b9b3-aebf59fa788c

theorem solution (a1 a2 a3 c1 c2 c3 : Nat) :
    Nat.gcd c1 (Nat.gcd c2 c3) ∣ (a1 * c2 * c3 + a2 * c1 * c3 + a3 * c1 * c2) := by
  let g := Nat.gcd c1 (Nat.gcd c2 c3)
  have hg1 : g ∣ c1 := Nat.gcd_dvd_left c1 (Nat.gcd c2 c3)
  have hg23 : g ∣ Nat.gcd c2 c3 := Nat.gcd_dvd_right c1 (Nat.gcd c2 c3)
  have hg2 : g ∣ c2 := Nat.dvd_trans hg23 (Nat.gcd_dvd_left c2 c3)
  have hterm1 : g ∣ a1 * c2 * c3 :=
    Nat.dvd_trans hg2 (Nat.dvd_trans (Nat.dvd_mul_left c2 a1) (Nat.dvd_mul_right (a1 * c2) c3))
  have hterm2 : g ∣ a2 * c1 * c3 :=
    Nat.dvd_trans hg1 (Nat.dvd_trans (Nat.dvd_mul_left c1 a2) (Nat.dvd_mul_right (a2 * c1) c3))
  have hterm3 : g ∣ a3 * c1 * c2 :=
    Nat.dvd_trans hg1 (Nat.dvd_trans (Nat.dvd_mul_left c1 a3) (Nat.dvd_mul_right (a3 * c1) c2))
  exact Nat.dvd_add (Nat.dvd_add hterm1 hterm2) hterm3
