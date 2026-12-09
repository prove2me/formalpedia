-- Prove2me | solution 1 for GeorgiGlashowCerts.all_24_georgi_glashow_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:32:36.244504+00:00
-- url     : https://prove2.me/submissions/8ac51fe7-7d23-4838-ba85-1cb690e94e9b

import Definitions.hex_f6.hex_d7.Def_GeorgiGlashowCerts_9MZT71
import Theorems.hex_2c.hex_18.Thm_GeorgiGlashowCerts_georgi_glashow_kraft_thresholds_verified
import Theorems.hex_96.hex_f9.Thm_GeorgiGlashowCerts_table1_confinement_and_adjoint_breaking_certified
import Theorems.hex_ca.hex_f5.Thm_GeorgiGlashowCerts_table2_free_energy_london_enclosures_certified
import Theorems.hex_b3.hex_1f.Thm_GeorgiGlashowCerts_table3_sharp_bakry_emery_certified

open GeorgiGlashowCerts

theorem solution :
    checkKraftThresholds = true ∧ checkT1All = true ∧ checkT2All = true ∧ checkT3All = true :=
  And.intro georgi_glashow_kraft_thresholds_verified
    (And.intro table1_confinement_and_adjoint_breaking_certified
      (And.intro table2_free_energy_london_enclosures_certified
        table3_sharp_bakry_emery_certified))
