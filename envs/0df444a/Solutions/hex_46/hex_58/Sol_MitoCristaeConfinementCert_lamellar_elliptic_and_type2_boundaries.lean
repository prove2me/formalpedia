-- Prove2me | solution 1 for MitoCristaeConfinementCert.lamellar_elliptic_and_type2_boundaries
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:37:41.022357+00:00
-- url     : https://prove2.me/submissions/8fb37fdd-7c68-450d-a3b2-8dd155b0b96a

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (p q eL eW : Int)
    (_hp : 0 < p) (hpltq : p < q) (heW : 0 < eW) (heL : eL < 0)
    (hParNeg : p * eL + q * eW < 0) :
    q * eL + p * eW < 0 /\ eL * eW < 0 := by
  have h1 : (q - p) * (eW - eL) > 0 := Int.mul_pos (by omega) (by omega)
  have hExp : (p * eL + q * eW) - (q * eL + p * eW) = (q - p) * (eW - eL) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hNeg : eL * eW < 0 := by
    have hpos : 0 < (-eL) * eW := Int.mul_pos (by omega) heW
    rw [Int.neg_mul] at hpos
    omega
  exact ⟨by omega, hNeg⟩
