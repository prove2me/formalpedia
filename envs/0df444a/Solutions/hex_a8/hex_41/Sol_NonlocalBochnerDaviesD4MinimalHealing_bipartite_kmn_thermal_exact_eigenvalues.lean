-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_thermal_exact_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:04:48.261383+00:00
-- url     : https://prove2.me/submissions/e67bd698-4dd6-4f6a-9740-27be1c066d84

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (m n a b : Int) :
    -- Cleared Part B eigenvalue on 1 (multiplied by 2*(m^2 + n^2)):
    (m * m + n * n) * (3 * a * n - b * m)
      + (m * m + n * n) * (2 * b * m - 4 * (n - 1) * a)
      - 4 * a * (m * m + n * n - n)
      = (m * m + n * n) * (b * m - a * n) + 4 * a * n ∧
    -- Symmetric specialization a = b (cleared by 2*(m^2+n^2)):
    (m * m + n * n) * (a * m - a * n) + 4 * a * n
      = a * (m * m * m - m * m * n + m * n * n - n * n * n + 4 * n) := by
  exact ⟨by grind, by grind⟩
