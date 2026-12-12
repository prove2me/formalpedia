-- Prove2me | solution 1 for QuantumKineticProofreading.T14_N1_pareto_universal_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:39:16.072854+00:00
-- url     : https://prove2.me/submissions/ab3882eb-4741-4ed0-afdc-c997a46166cd

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_6c.hex_b3.Thm_QuantumKineticProofreading_int_mul_nonneg
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q r s Om g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hrs : r < s) (hOm : 0 < Om) (hg : 0 < g) (hgp : 0 ≤ gphi) :
    0 < 2 * (Om * Om) * (p * p) * (g * g) * (s - r) * (q - p) * (4 * (Om * Om) + g * g + g * gphi) := by
  have h1 : 0 < 2 * (Om * Om) := int_mul_pos (by omega) (int_mul_pos hOm hOm)
  have h2 : 0 < p * p := int_mul_pos hp hp
  have h3 : 0 < g * g := int_mul_pos hg hg
  have h4 : 0 < s - r := by omega
  have h5 : 0 < q - p := by omega
  have hggp : 0 ≤ g * gphi := int_mul_nonneg (by omega) hgp
  have hOm4 : 0 < 4 * (Om * Om) := int_mul_pos (by omega) (int_mul_pos hOm hOm)
  have h6 : 0 < 4 * (Om * Om) + g * g + g * gphi := by omega
  exact int_mul_pos (int_mul_pos (int_mul_pos (int_mul_pos (int_mul_pos h1 h2) h3) h4) h5) h6
