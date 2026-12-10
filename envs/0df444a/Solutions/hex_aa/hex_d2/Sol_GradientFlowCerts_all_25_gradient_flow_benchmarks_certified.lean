-- Prove2me | solution 1 for GradientFlowCerts.all_25_gradient_flow_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:19:43.898277+00:00
-- url     : https://prove2.me/submissions/1db11633-cc17-45a3-9425-2063dc56798b

import Definitions.hex_f2.hex_36.Def_GradientFlowCerts_95XVC1
import Theorems.hex_a0.hex_96.Thm_GradientFlowCerts_liouville_combinatorics_verified
import Theorems.hex_e1.hex_89.Thm_GradientFlowCerts_table1_2d_flow_and_trivializing_certified
import Theorems.hex_36.hex_6d.Thm_GradientFlowCerts_table2_lipschitz_and_jacobian_certified
import Theorems.hex_c6.hex_40.Thm_GradientFlowCerts_table3_pushforward_lsi_certified

open GradientFlowCerts

theorem solution :
    check_liouville_combinatorics = true /\
    check_table1_flow2d = true /\
    check_table2_lipschitz = true /\
    check_table3_lsi = true := by
  exact And.intro liouville_combinatorics_verified
    (And.intro table1_2d_flow_and_trivializing_certified
      (And.intro table2_lipschitz_and_jacobian_certified table3_pushforward_lsi_certified))
