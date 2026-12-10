-- Prove2me | solution 1 for ZeemanBochnerTwoLoopCerts.thm1_twisted_circulant_split_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:01:04.586467+00:00
-- url     : https://prove2.me/submissions/5cd2242a-5bc2-4109-9c0e-1170d168b869

theorem solution :
    Nat.blt 2 (2 * 2) = true ∧
    Nat.blt (2 * 2) (3 * 3) = true ∧
    Nat.blt (141421356 * 141421356) (2 * 100000000 * 100000000) = true ∧
    Nat.blt (2 * 100000000 * 100000000) (141421357 * 141421357) = true ∧
    Nat.blt (173205080 * 173205080) (3 * 100000000 * 100000000) = true ∧
    Nat.blt (3 * 100000000 * 100000000) (173205081 * 173205081) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
