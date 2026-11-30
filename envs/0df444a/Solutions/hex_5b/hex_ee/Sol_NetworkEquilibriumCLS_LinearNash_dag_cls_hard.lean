-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.dag_cls_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:02:14.078113+00:00
-- url     : https://prove2.me/submissions/b45c83e8-1d91-4966-922f-89af384bb7c3

import Theorems.hex_02.hex_aa.Thm_UnaryQuadraticKKT_Hardness_quadratic_kkt_cls_hard
import Theorems.hex_a2.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_to_bilinear
import Theorems.hex_a3.hex_6b.Thm_NetworkEquilibriumCLS_LinearNash_bilinear_coordination_reduces
import Theorems.hex_97.hex_84.Thm_NetworkEquilibriumCLS_LinearNash_coordination_dag_reduces
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution : CLSHard dagSearch :=
  clsHard_trans (clsHard_trans (clsHard_trans UnaryQuadraticKKT.Hardness.quadratic_kkt_cls_hard
    quadratic_to_bilinear) bilinear_coordination_reduces) coordination_dag_reduces
