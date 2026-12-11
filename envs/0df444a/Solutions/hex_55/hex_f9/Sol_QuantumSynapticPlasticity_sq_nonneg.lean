-- Prove2me | solution 1 for QuantumSynapticPlasticity.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:46:32.259853+00:00
-- url     : https://prove2.me/submissions/2830222b-f911-4d8d-ae79-25e661fb5232

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
