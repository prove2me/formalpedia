-- Prove2me | solution 1 for CloverQcdCerts.all_clover_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:45:30.127795+00:00
-- url     : https://prove2.me/submissions/d4f6f944-4d4e-4f20-a1a2-0c9a2fa8f4f2

import Definitions.hex_93.hex_44.Def_CloverQcdCerts_88CVDM
import Theorems.hex_42.hex_39.Thm_CloverQcdCerts_all_beta_4d_clover_ok
import Theorems.hex_b7.hex_e6.Thm_CloverQcdCerts_be4d_clover_ok
import Theorems.hex_91.hex_ab.Thm_CloverQcdCerts_clover_combinatorics_ok
import Theorems.hex_75.hex_c9.Thm_CloverQcdCerts_exact_2d_su2_clover_ok

open CloverQcdCerts

theorem solution :
    check_4d_all_beta_clover = true ∧
    check_2d_constant_su2_clover = true ∧
    check_4d_bakry_emery_clover = true ∧
    check_clover_combinatorics = true := by
  exact ⟨all_beta_4d_clover_ok, exact_2d_su2_clover_ok, be4d_clover_ok, clover_combinatorics_ok⟩
