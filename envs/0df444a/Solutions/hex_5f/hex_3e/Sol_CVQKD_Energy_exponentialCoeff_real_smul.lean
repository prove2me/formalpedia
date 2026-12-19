-- Prove2me | solution 1 for CVQKD.Energy.exponentialCoeff_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:14.79875+00:00
-- url     : https://prove2.me/submissions/60b73d62-3d49-4d0b-928e-72220e50571a

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem solution (r : ℝ) (α : Amplitudes M) (d : Occupation M) :
    exponentialCoeff (r • α) d = (r ^ d.degree : ℝ) • exponentialCoeff α d := by
  simp only [exponentialCoeff, PiLp.smul_apply, Complex.real_smul, mul_pow,
    Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  push_cast
  ring
