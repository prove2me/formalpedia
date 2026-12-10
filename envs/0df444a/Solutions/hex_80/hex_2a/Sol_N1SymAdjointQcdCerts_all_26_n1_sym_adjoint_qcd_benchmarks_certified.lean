-- Prove2me | solution 1 for N1SymAdjointQcdCerts.all_26_n1_sym_adjoint_qcd_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:17:27.832943+00:00
-- url     : https://prove2.me/submissions/60ee2c52-1fbb-4e6b-b2e5-273df30af777

import Definitions.hex_d9.hex_81.Def_N1SymAdjointQcdCerts_9B0RCN
import Theorems.hex_75.hex_7f.Thm_N1SymAdjointQcdCerts_n1_sym_combinatorics_verified
import Theorems.hex_7f.hex_e9.Thm_N1SymAdjointQcdCerts_table1_confinement_certified
import Theorems.hex_ee.hex_fe.Thm_N1SymAdjointQcdCerts_table2_free_energy_and_condensate_certified
import Theorems.hex_1c.hex_9d.Thm_N1SymAdjointQcdCerts_table3_planar_curvature_certified

open N1SymAdjointQcdCerts

theorem solution :
    (check_z2_parity_d3 = true /\ check_z2_parity_d4 = true /\ check_adjoint_casimir_and_ricci = true) /\
    check_table1_confinement = true /\
    check_table2_free_energy = true /\
    check_table3_planar_curvature = true := by
  exact And.intro n1_sym_combinatorics_verified
    (And.intro table1_confinement_certified
      (And.intro table2_free_energy_and_condensate_certified table3_planar_curvature_certified))
