-- Prove2me | solution 1 for MitoCristaeConfinementCert.water_loss_q_ceiling_and_damping_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:40:34.41975+00:00
-- url     : https://prove2.me/submissions/31fed602-9e73-4591-91ff-5250dd04206c

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (w eps_eff eps_im gN gD Q_loss gamma_c : Int)
    (hw : 0 < w) (_he : 0 < eps_eff) (_hi : 0 < eps_im) (_hgN : 0 < gN) (_hgD : 0 < gD) (hQ : 0 < Q_loss)
    (hQceil : Q_loss * (gN * eps_im) <= gD * eps_eff)
    (hDef : gamma_c * Q_loss = w) :
    w * (gN * eps_im) <= gamma_c * (gD * eps_eff) := by
  have hgc_nn : 0 <= gamma_c := by
    by_cases h : 0 <= gamma_c
    · exact h
    · have hp : 0 < (-gamma_c) * Q_loss := Int.mul_pos (by omega) hQ
      rw [Int.neg_mul] at hp
      omega
  have h1 : gamma_c * (Q_loss * (gN * eps_im)) <= gamma_c * (gD * eps_eff) :=
    Int.mul_le_mul_of_nonneg_left hQceil hgc_nn
  have hAssoc : gamma_c * (Q_loss * (gN * eps_im)) = (gamma_c * Q_loss) * (gN * eps_im) :=
    (Int.mul_assoc gamma_c Q_loss (gN * eps_im)).symm
  rw [hAssoc, hDef] at h1
  exact h1
