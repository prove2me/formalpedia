-- Prove2me | solution 1 for MMSAuditStability.evalBHom_pos_of_allColsPosRect
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:35:26.038558+00:00
-- url     : https://prove2.me/submissions/61d48281-3d20-4cd2-a710-de1484739e42

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_23.hex_03.Thm_MMSAuditStability_allColsPosRect_implies_col
import Theorems.hex_4f.hex_20.Thm_MMSAuditStability_evalColsSum_eq_evalBHomRect
import Theorems.hex_d5.hex_2b.Thm_MMSAuditStability_evalColsSum_pos_of_posCols
import Theorems.hex_5d.hex_1b.Thm_MMSAuditStability_evalHomSubst_pos_of_allPos

open MMSAuditStability

theorem solution (U1 U2 U3 U4 W1 W2 W3 W4 : Int) (du dw : Nat) (P : BPoly)
    (h : allColsPosRect U1 U2 U3 U4 W1 W2 W3 W4 du dw P = true)
    (x y z t : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hzt : 0 < z + t) :
    0 < evalBHom (U1 * x + U2 * y) (U3 * x + U4 * y) du (W1 * z + W2 * t) (W3 * z + W4 * t) dw P := by
  rw [← evalColsSum_eq_evalBHomRect]
  have hcols := allColsPosRect_implies_col U1 U2 U3 U4 W1 W2 W3 W4 du dw P h
  exact evalColsSum_pos_of_posCols x y (W1 * z + W2 * t) (W3 * z + W4 * t) dw _ 0 (du + 1)
    hx hy hxy (Nat.zero_lt_succ du) (fun i _ hi =>
      evalHomSubst_pos_of_allPos W1 W2 W3 W4 dw _ (hcols i (by omega)) z t hz ht hzt)
