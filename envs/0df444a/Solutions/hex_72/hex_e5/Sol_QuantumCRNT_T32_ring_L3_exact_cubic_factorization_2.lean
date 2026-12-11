-- Prove2me | solution 2 for QuantumCRNT.T32_ring_L3_exact_cubic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:41:41.536386+00:00
-- url     : https://prove2.me/submissions/069d40cd-0ad1-4096-870e-7e1d2ff7bbf8

theorem solution (lam s : Int) :
    (lam + s) * (lam * lam + 3 * s * lam + 4 * (s * s)) =
    lam * lam * lam + 4 * s * (lam * lam) + 7 * (s * s) * lam + 4 * (s * s * s) := by
  simp only [Int.add_mul, Int.mul_add]
  have a1 : lam * (lam * lam) = lam * lam * lam := by ac_rfl
  have a2 : lam * (3 * s * lam) = 3 * (s * (lam * lam)) := by ac_rfl
  have a3 : lam * (4 * (s * s)) = 4 * ((s * s) * lam) := by ac_rfl
  have a4 : s * (3 * s * lam) = 3 * ((s * s) * lam) := by ac_rfl
  have a5 : s * (4 * (s * s)) = 4 * (s * s * s) := by ac_rfl
  have a6 : 4 * s * (lam * lam) = 4 * (s * (lam * lam)) := by ac_rfl
  have a7 : 7 * (s * s) * lam = 7 * ((s * s) * lam) := by ac_rfl
  rw [a1, a2, a3, a4, a5, a6, a7]
  omega
