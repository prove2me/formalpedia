-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.grassmann_all_qnm_saturation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:01:55.118114+00:00
-- url     : https://prove2.me/submissions/12403b11-3684-4cee-b09e-9c23181668ac


theorem solution (q A B : Int) (hq : q ≥ 2) (hA : A ≥ 3) (hB : B ≥ 3) :
    let k := q * A * B
    let a1 := q * (A + B - 1) - 1
    let c2 := (q + 1) * (q + 1)
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c (q * (A - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (q * (B - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (-1)              > (a1 + 4) * c2 ∧
    f4c (-(q + 1))        > (a1 + 4) * c2 := by
  dsimp only
  have hqq : 2 * 2 ≤ q * q := Int.mul_le_mul hq hq (by decide) (by omega)
  have PA : 0 < A * (q * q - 1) + 2 * q + 2 := by
    have := Int.mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ q * q - 1 by omega); omega
  have PB : 0 < B * (q * q - 1) + 2 * q + 2 := by
    have := Int.mul_nonneg (show 0 ≤ B by omega) (show 0 ≤ q * q - 1 by omega); omega
  have RA := Int.mul_pos (Int.mul_pos (show 0 < q by omega) (show 0 < B by omega)) PA
  have RB := Int.mul_pos (Int.mul_pos (show 0 < q by omega) (show 0 < A by omega)) PB
  have K : 0 < q * A * B * (q * q + 2 * q - 1) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have S3 : 0 < q * (A + B - 1) := Int.mul_pos (by omega) (by omega)
  have S4 : 0 < (q + 1) * q * (A + B) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨by grind, by grind, by grind, by grind⟩
