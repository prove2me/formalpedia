-- Prove2me | solution 1 for WilsonQcdCerts.all_24_wilson_qcd_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:41:25.909788+00:00
-- url     : https://prove2.me/submissions/21cf136c-1ce1-4788-a87b-ea0284a3db0f

import Definitions.hex_69.hex_3f.Def_WilsonQcdCerts_9RWB3T
import Theorems.hex_23.hex_e5.Thm_WilsonQcdCerts_table1_qcd_free_energy_certified
import Theorems.hex_ea.hex_84.Thm_WilsonQcdCerts_table2_plaquette_condensate_certified
import Theorems.hex_15.hex_7a.Thm_WilsonQcdCerts_table3_bakry_emery_veneziano_certified
import Theorems.hex_80.hex_6e.Thm_WilsonQcdCerts_wilson_qcd_combinatorics_verified

open WilsonQcdCerts

theorem solution :
    checkCombAll = true ∧ checkT1All = true ∧ checkT2All = true ∧ checkT3All = true :=
  And.intro wilson_qcd_combinatorics_verified
    (And.intro table1_qcd_free_energy_certified
      (And.intro table2_plaquette_condensate_certified
        table3_bakry_emery_veneziano_certified))
