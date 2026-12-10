-- Prove2me | solution 1 for OverlapGinspargWilsonCerts.all_25_overlap_qcd_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:32:46.702975+00:00
-- url     : https://prove2.me/submissions/7f88ee48-d0f7-42b6-ad2c-ad1a298914f9

import Definitions.hex_f8.hex_cd.Def_OverlapGinspargWilsonCerts_8PGVM8
import Theorems.hex_eb.hex_2c.Thm_OverlapGinspargWilsonCerts_eps_max_2d_4d_certified
import Theorems.hex_f8.hex_34.Thm_OverlapGinspargWilsonCerts_table1_locality_and_topology_certified
import Theorems.hex_f7.hex_e7.Thm_OverlapGinspargWilsonCerts_table2_admissible_free_energy_certified
import Theorems.hex_92.hex_e1.Thm_OverlapGinspargWilsonCerts_table3_overlap_force_certified

open OverlapGinspargWilsonCerts

theorem solution :
    check_eps_max_2d_4d = true /\
    check_table1_locality = true /\
    check_table2_free_energy = true /\
    check_table3_force = true := by
  exact And.intro eps_max_2d_4d_certified
    (And.intro table1_locality_and_topology_certified
      (And.intro table2_admissible_free_energy_certified table3_overlap_force_certified))
