-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm26_KN_suN_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:43:13.101896+00:00
-- url     : https://prove2.me/submissions/8a567179-6c6d-4154-bfd2-0b244a7c6097

theorem solution (N : Int) (hN : 2 <= N) :
    3 * N * N - (N * N + 2) = 2 * (N * N - 1) /\ 0 < N * N - 1 := by
  constructor
  · grind
  · have h1 : 0 <= N - 2 := by omega
    have h2 : N * N - 4 = (N - 2) * (N + 2) := by grind
    have h3 : 0 <= (N - 2) * (N + 2) := Int.mul_nonneg h1 (by omega)
    omega
