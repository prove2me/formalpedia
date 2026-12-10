-- Prove2me | solution 1 for SpatialStringTensionCerts.multiplier_ge_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:07:18.00498+00:00
-- url     : https://prove2.me/submissions/bbbab6c5-2d8b-4732-98ed-605c6e0933fe

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH
import Theorems.hex_c6.hex_0e.Thm_SpatialStringTensionCerts_one_le_pow_pure
import Theorems.hex_80.hex_59.Thm_SpatialStringTensionCerts_one_mul_pure

open SpatialStringTensionCerts

theorem solution (M r : Nat) (hM : 1 ≤ M) :
    M ≤ M ^ (r + 1) := by
  have h1 : 1 * M ≤ M ^ r * M := Nat.mul_le_mul (one_le_pow_pure M r hM) (Nat.le_refl M)
  exact Eq.subst (motive := fun x => x ≤ M ^ r * M) (one_mul_pure M).symm h1
