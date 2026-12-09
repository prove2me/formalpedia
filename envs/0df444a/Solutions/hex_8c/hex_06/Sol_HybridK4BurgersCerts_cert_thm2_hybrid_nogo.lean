-- Prove2me | solution 1 for HybridK4BurgersCerts.cert_thm2_hybrid_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:30:46.161099+00:00
-- url     : https://prove2.me/submissions/99bf08c9-baed-4662-8029-807524c15764

import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts

theorem solution :
    (2 * 1 * 5 == 10)
    && (3 * 2 * 6 == 36)
    && (4 * 3 * 7 == 84)
    && (5 * 4 * 8 == 160)
    && Nat.blt 36 125
    && Nat.blt 7 70
    && checkAllNat 20 (fun i =>
      let N := i + 6
      Nat.blt (6 * 14) ((N - 2) * (N - 3) * (N + 1) + 1)) = true := by
  rfl
