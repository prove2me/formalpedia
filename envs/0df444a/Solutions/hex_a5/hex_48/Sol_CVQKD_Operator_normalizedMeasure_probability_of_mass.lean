-- Prove2me | solution 1 for CVQKD.Operator.normalizedMeasure_probability_of_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:12.844218+00:00
-- url     : https://prove2.me/submissions/2af82c8f-bc4a-4ea0-be20-87f37717a37d

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos
import Mathlib.Data.Finsupp.Encodable

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hmass : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η)) :
    IsProbabilityMeasure (normalizedMeasure n η) := by
  refine ⟨?_⟩
  rw [normalizedMeasure, Measure.smul_apply, smul_eq_mul, hmass]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (normalizingMass_pos n hn hη0 hη1)))
    ENNReal.ofReal_ne_top
