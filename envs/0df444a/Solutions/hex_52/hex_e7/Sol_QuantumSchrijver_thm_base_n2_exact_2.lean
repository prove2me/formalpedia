-- Prove2me | solution 2 for QuantumSchrijver.thm_base_n2_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:42:58.450728+00:00
-- url     : https://prove2.me/submissions/835ebb45-cf99-4a81-8f73-71cb020bcddc

theorem solution (p q S : Int) (h : p + q = S) :
    (S - p) * (S - q) = p * q := by
  have h1 : S - p = q := by omega
  have h2 : S - q = p := by omega
  rw [h1, h2, Int.mul_comm]
