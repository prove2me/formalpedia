-- Prove2me | solution 1 for N1SymAdjointQcdCerts.n1_sym_combinatorics_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:16:25.464863+00:00
-- url     : https://prove2.me/submissions/ddd99c1f-e4a4-4900-8328-0088cf4f45e9

import Definitions.hex_d9.hex_81.Def_N1SymAdjointQcdCerts_9B0RCN

open N1SymAdjointQcdCerts

theorem solution :
    check_z2_parity_d3 = true /\ check_z2_parity_d4 = true /\ check_adjoint_casimir_and_ricci = true := by
  exact And.intro rfl (And.intro rfl rfl)
