-- Prove2me | solution 1 for DephasingAugmentedBsm.thm03_zeno_inverse_square_decay
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:04:39.519311+00:00
-- url     : https://prove2.me/submissions/fe3b5d7e-22bc-444f-b574-87740e08c396

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution
    (rw rm dw gm gw gmin kap : Int)
    (hrw : 0 ≤ rw) (hrm : 0 ≤ rm) (hgmin : 0 < gmin) (hgm : gmin ≤ gm) (hgw : gmin ≤ gw)
    (hkap : 4 * kap ≤ 4 * dw + gmin) :
    let psi := rm + gm * (gm + 2 * gw + 2 * dw - 2 * kap)
    let phi := rw + gw * (gw + 2 * dw - 2 * kap)
    5 * (gmin * gmin) ≤ 2 * psi ∧ gmin * gmin ≤ 2 * phi ∧ 0 < 2 * psi ∧ 0 < 2 * phi := by
  have hg2 : 0 < gmin * gmin := int_mul_pos hgmin hgmin
  have h1 : 5 * gmin ≤ 2 * (gm + 2 * gw + 2 * dw - 2 * kap) := by omega
  have h2 : gmin ≤ 2 * (gw + 2 * dw - 2 * kap) := by omega
  have hmul1 : 5 * (gmin * gmin) ≤ gm * (2 * (gm + 2 * gw + 2 * dw - 2 * kap)) := by
    have ha : 0 ≤ (gm - gmin) * (5 * gmin) := int_mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ gm * (2 * (gm + 2 * gw + 2 * dw - 2 * kap) - 5 * gmin) :=
      int_mul_nonneg (by omega) (by omega)
    have hrew : gm * (2 * (gm + 2 * gw + 2 * dw - 2 * kap)) - 5 * (gmin * gmin) =
        (gm - gmin) * (5 * gmin) + gm * (2 * (gm + 2 * gw + 2 * dw - 2 * kap) - 5 * gmin) := by grind
    omega
  have hmul2 : gmin * gmin ≤ gw * (2 * (gw + 2 * dw - 2 * kap)) := by
    have ha : 0 ≤ (gw - gmin) * gmin := int_mul_nonneg (by omega) (by omega)
    have hb : 0 ≤ gw * (2 * (gw + 2 * dw - 2 * kap) - gmin) := int_mul_nonneg (by omega) (by omega)
    have hrew : gw * (2 * (gw + 2 * dw - 2 * kap)) - gmin * gmin =
        (gw - gmin) * gmin + gw * (2 * (gw + 2 * dw - 2 * kap) - gmin) := by grind
    omega
  have hrew1 : 2 * (rm + gm * (gm + 2 * gw + 2 * dw - 2 * kap)) =
      2 * rm + gm * (2 * (gm + 2 * gw + 2 * dw - 2 * kap)) := by grind
  have hrew2 : 2 * (rw + gw * (gw + 2 * dw - 2 * kap)) =
      2 * rw + gw * (2 * (gw + 2 * dw - 2 * kap)) := by grind
  refine ⟨by omega, by omega, by omega, by omega⟩
