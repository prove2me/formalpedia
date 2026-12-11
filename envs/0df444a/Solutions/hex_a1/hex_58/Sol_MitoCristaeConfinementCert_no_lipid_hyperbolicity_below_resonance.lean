-- Prove2me | solution 1 for MitoCristaeConfinementCert.no_lipid_hyperbolicity_below_resonance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:38:31.31954+00:00
-- url     : https://prove2.me/submissions/4ac6b8e7-69de-458d-a4f1-8299d5b10fce

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_fc.hex_af.Thm_MitoCristaeConfinementCert_int_sq_nonneg

open MitoCristaeConfinementCert

theorem solution (eps_inf d_eps w0 nu_m denom : Int)
    (_heps : 0 < eps_inf) (hd : 0 <= d_eps) (hpos : 0 < nu_m) (hlt : nu_m < w0) (_hden : 0 < denom) :
    0 < w0 * w0 - nu_m * nu_m /\
    eps_inf * denom <= eps_inf * denom + d_eps * (w0 * w0) * (w0 * w0 - nu_m * nu_m) /\
    87 * 87 - 71 * 71 = 2528 := by
  have hdiff : 0 < w0 * w0 - nu_m * nu_m := by
    have h1 : nu_m * nu_m < nu_m * w0 := Int.mul_lt_mul_of_pos_left hlt hpos
    have h2 : nu_m * w0 < w0 * w0 := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  have hw0sq : 0 <= w0 * w0 := int_sq_nonneg w0
  have hterm : 0 <= d_eps * (w0 * w0) * (w0 * w0 - nu_m * nu_m) :=
    Int.mul_nonneg (Int.mul_nonneg hd hw0sq) (by omega)
  exact ⟨hdiff, by omega, rfl⟩
