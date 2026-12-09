-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.quartic_p2_bound_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:52:23.303297+00:00
-- url     : https://prove2.me/submissions/a48f8ede-07ea-418c-bab6-2335264bd061

import Theorems.hex_58.hex_f3.Thm_UniversalHermitianLaplacianEnergy_quartic_p2_bound_identity
import Theorems.hex_42.hex_66.Thm_UniversalHermitianLaplacianEnergy_sq_nonneg

open UniversalHermitianLaplacianEnergy

theorem solution (n k : Int) (hn : 0 <= n) (hk : 0 <= k) :
    256 * (k * k * k * (n - k)) <= 27 * (n * n * (n * n)) := by
  have hid := quartic_p2_bound_identity n k
  have h1 : 0 <= (4 * k - 3 * n) * (4 * k - 3 * n) := sq_nonneg (4 * k - 3 * n)
  have h2 : 0 <= 16 * (k * k) + 8 * (k * n) + 3 * (n * n) := by
    have a : 0 <= k * k := sq_nonneg k
    have b : 0 <= k * n := Int.mul_nonneg hk hn
    have c : 0 <= n * n := sq_nonneg n
    omega
  have hp : 0 <= ((4 * k - 3 * n) * (4 * k - 3 * n)) * (16 * (k * k) + 8 * (k * n) + 3 * (n * n)) :=
    Int.mul_nonneg h1 h2
  omega
