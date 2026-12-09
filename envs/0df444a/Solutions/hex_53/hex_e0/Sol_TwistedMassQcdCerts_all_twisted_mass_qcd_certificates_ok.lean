-- Prove2me | solution 1 for TwistedMassQcdCerts.all_twisted_mass_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:34:49.59763+00:00
-- url     : https://prove2.me/submissions/5ff2100a-31f3-4b50-b3e8-7af90b0028ba

import Definitions.hex_cf.hex_75.Def_TwistedMassQcdCerts_86XVVW
import Theorems.hex_06.hex_8c.Thm_TwistedMassQcdCerts_all_beta_4d_ward_ok
import Theorems.hex_0f.hex_80.Thm_TwistedMassQcdCerts_be4d_twisted_mass_ok
import Theorems.hex_73.hex_20.Thm_TwistedMassQcdCerts_exact_1d_su2_twisted_mass_ok
import Theorems.hex_5d.hex_53.Thm_TwistedMassQcdCerts_exact_2d_midpoint_ok

open TwistedMassQcdCerts

theorem solution :
    check_1d_su2_twisted_mass = true ∧
    check_2d_midpoint_exact = true ∧
    check_4d_all_beta_ward = true ∧
    check_4d_bakry_emery_tm = true := by
  exact ⟨exact_1d_su2_twisted_mass_ok, exact_2d_midpoint_ok, all_beta_4d_ward_ok, be4d_twisted_mass_ok⟩
