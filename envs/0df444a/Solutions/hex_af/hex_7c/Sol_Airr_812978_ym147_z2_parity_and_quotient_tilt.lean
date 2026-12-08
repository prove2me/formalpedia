-- Prove2me | solution 1 for Airr_812978.ym147_z2_parity_and_quotient_tilt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:47:12.098784+00:00
-- url     : https://prove2.me/submissions/9c1219da-1c22-4c10-b5a6-df0d94333c3b

theorem solution :
    -- Even-N gradient shift 1/(4 N^3) at N = 4 (256), N = 6 (864), vs SU(2) pseudoreal 1/16
    -- Quotient-tilt q(1/4) = 40/9, q(1/2) = 8, margin m(1/2) = 3/2
    Nat.beq (4 * 4 * 4 * 4) 256 = true ∧
    Nat.beq (4 * 6 * 6 * 6) 864 = true ∧
    Nat.beq (4 * 2 * 2) 16 = true ∧
    Nat.beq ((3 * 4 - 2) * 4) 40 = true ∧
    Nat.beq ((4 - 1) * (4 - 1)) 9 = true ∧
    Nat.beq ((3 * 2 - 2) * 2) 8 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
