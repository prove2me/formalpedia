-- Prove2me | solution 1 for DomainWallCerts.all_25_domain_wall_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:53:20.767638+00:00
-- url     : https://prove2.me/submissions/8b12018f-6134-46cc-8a10-8f02a2b79396

import Definitions.hex_d0.hex_f7.Def_DomainWallCerts_9HYBDM
import Theorems.hex_ad.hex_1b.Thm_DomainWallCerts_spectral_combinatorics_verified
import Theorems.hex_52.hex_29.Thm_DomainWallCerts_table1_gw_and_mres_certified
import Theorems.hex_4e.hex_e9.Thm_DomainWallCerts_table2_free_energy_enclosures_certified
import Theorems.hex_46.hex_56.Thm_DomainWallCerts_table3_hmc_force_bounds_certified

open DomainWallCerts

theorem solution :
    check_spectral_combinatorics = true /\
    check_table1_gw_decay = true /\
    check_table2_free_energy = true /\
    check_table3_hmc_force = true := by
  exact And.intro spectral_combinatorics_verified
    (And.intro table1_gw_and_mres_certified
      (And.intro table2_free_energy_enclosures_certified table3_hmc_force_bounds_certified))
