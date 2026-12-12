-- Prove2me | solution 1 for D4Oa4IsotropicCloverAndTopology.thm10_master_cycle15_all_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:41:51.634163+00:00
-- url     : https://prove2.me/submissions/c248c66b-f78c-4330-87c3-d195257d8607

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F
import Theorems.hex_e7.hex_d4.Thm_D4Oa4IsotropicCloverAndTopology_thm01_clover_counts_and_bivector_gram
import Theorems.hex_64.hex_44.Thm_D4Oa4IsotropicCloverAndTopology_thm02_exact_oa2_isotropic_arithmetic_progression
import Theorems.hex_e4.hex_44.Thm_D4Oa4IsotropicCloverAndTopology_thm04_unique_oa4_isotropic_3clover_fstar
import Theorems.hex_0b.hex_18.Thm_D4Oa4IsotropicCloverAndTopology_thm05_z4_elementary_clover_anisotropic_nogo
import Theorems.hex_95.hex_ab.Thm_D4Oa4IsotropicCloverAndTopology_thm06_exact_sd_asd_chiral_algebra_and_parity_swap
import Theorems.hex_12.hex_f4.Thm_D4Oa4IsotropicCloverAndTopology_thm07_exact_oa4_isotropic_topological_charge_density
import Theorems.hex_7a.hex_e2.Thm_D4Oa4IsotropicCloverAndTopology_thm08_exact_oh48_pseudoscalar_a1m_and_schur_zero_mixing
import Theorems.hex_f0.hex_43.Thm_D4Oa4IsotropicCloverAndTopology_thm09_all_528_clover_loops_origin_anchored_closed

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem solution :
    checkThm01 = true ∧
    checkThm02 = true ∧
    checkThm03And04 = true ∧
    (∀ wk ws wr : Int,
      wk + ws + wr = 15 →
      5 * wk + 8 * ws + 11 * wr = 0 →
      7 * wk - 8 * ws + 37 * wr = 0 →
      wk = 32 ∧ ws = -9 ∧ wr = -8) ∧
    checkThm05 = true ∧
    checkThm06 = true ∧
    (∀ k2 p2 a : Int,
      (60 - a ^ 4 * k2 ^ 2) * (60 - a ^ 4 * p2 ^ 2) =
      3600 - 60 * a ^ 4 * (k2 ^ 2 + p2 ^ 2) + a ^ 8 * k2 ^ 2 * p2 ^ 2) ∧
    (∀ k0 k1 p2 p3 a : Int,
      (6 - a ^ 2 * (k0 ^ 2 + k1 ^ 2)) * (6 - a ^ 2 * (p2 ^ 2 + p3 ^ 2)) =
      36 - 6 * a ^ 2 * (k0 ^ 2 + k1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
      a ^ 4 * (k0 ^ 2 + k1 ^ 2) * (p2 ^ 2 + p3 ^ 2)) ∧
    checkThm08 = true ∧
    checkThm09 = true := by
  exact ⟨thm01_clover_counts_and_bivector_gram,
         thm02_exact_oa2_isotropic_arithmetic_progression,
         thm04_unique_oa4_isotropic_3clover_fstar.1,
         thm04_unique_oa4_isotropic_3clover_fstar.2,
         thm05_z4_elementary_clover_anisotropic_nogo,
         thm06_exact_sd_asd_chiral_algebra_and_parity_swap,
         thm07_exact_oa4_isotropic_topological_charge_density.1,
         thm07_exact_oa4_isotropic_topological_charge_density.2,
         thm08_exact_oh48_pseudoscalar_a1m_and_schur_zero_mixing,
         thm09_all_528_clover_loops_origin_anchored_closed⟩
