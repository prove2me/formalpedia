-- Prove2me | solution 1 for QuantumMetrologyGeometry.cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:26:30.466682+00:00
-- url     : https://prove2.me/submissions/c33a7817-4848-46b8-b51d-5f8340da0af3

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_8f.hex_7b.Thm_QuantumMetrologyGeometry_lagrange_step
import Theorems.hex_e6.hex_92.Thm_QuantumMetrologyGeometry_sumCrossSq_nonneg

open QuantumMetrologyGeometry

theorem solution : ∀ l : List (Int × Int),
    sumDot l * sumDot l ≤ sumSqFst l * sumSqSnd l
  | [] => by simp [sumDot, sumSqFst, sumSqSnd]
  | (a, b) :: rest => by
      simp only [sumDot, sumSqFst, sumSqSnd]
      have ih := solution rest
      have hcross := sumCrossSq_nonneg a b rest
      have hlag := lagrange_step a b rest
      grind
