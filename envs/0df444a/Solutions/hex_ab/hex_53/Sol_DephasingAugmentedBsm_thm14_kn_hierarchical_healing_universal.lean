-- Prove2me | solution 1 for DephasingAugmentedBsm.thm14_kn_hierarchical_healing_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:07:40.536165+00:00
-- url     : https://prove2.me/submissions/9d3bfc0e-430c-4793-a70b-a965349d7d17

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos
import Theorems.hex_36.hex_c4.Thm_DephasingAugmentedBsm_int_sq_nonneg

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (P D g kap : Int) (hD : 0 < D) :
    -- Homogenized degree-4 H(P/D, G/D) * D^4 at G = D/3 (scale P->3P, D->3D, G->D):
    let H_third := D ^ 2 * (3 * P) * (6 * P + 3 * D)
                 + 2 * D * (3 * D - 3 * P) * (6 * P + 3 * D) * (3 * D)
                 + (3 * D - 3 * P) * (3 * D - 6 * P) * (3 * D) ^ 2
    0 < H_third ∧
    -- Exact p -> 1^- factorization of hierarchical secular polynomial:
    (2 * g ^ 2 * kap - 3 * g ^ 2 - 4 * g * kap ^ 2 + 6 * g * kap) =
      g * (2 * kap - g) * (3 - 2 * kap) := by
  constructor
  · have hrew :
        2 * (D ^ 2 * (3 * P) * (6 * P + 3 * D)
             + 2 * D * (3 * D - 3 * P) * (6 * P + 3 * D) * (3 * D)
             + (3 * D - 3 * P) * (3 * D - 6 * P) * (3 * D) ^ 2)
      = 9 * (D * D) * ((4 * P - 5 * D) * (4 * P - 5 * D) + 5 * (D * D)) := by grind
    have hD2 : 0 < D * D := int_mul_pos hD hD
    have hsq : 0 ≤ (4 * P - 5 * D) * (4 * P - 5 * D) := int_sq_nonneg (4 * P - 5 * D)
    have hpos : 0 < 9 * (D * D) * ((4 * P - 5 * D) * (4 * P - 5 * D) + 5 * (D * D)) :=
      int_mul_pos (by omega) (by omega)
    omega
  · grind
