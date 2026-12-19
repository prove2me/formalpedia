-- Prove2me | solution 1 for CVQKD.Parallel.SourceReplacement.density_change
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:43.947021+00:00
-- url     : https://prove2.me/submissions/988b7eed-6205-4e60-ab6e-37c1655bebb0

import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = p.val ^ (2 * n) *
      gaussianDensity n (modulationVariance p) (preparation n p x) := by
  have hp0 : p.val ≠ 0 := p.pos.ne'
  have hq : 1 - p.val ^ 2 ≠ 0 := p.gap_pos.ne'
  rw [aliceDensity_eq, gaussianDensity, preparation_norm_sq, modulationVariance]
  have he : -(p.val ^ 2 * ‖x‖ ^ 2) / (p.val ^ 2 / (1 - p.val ^ 2)) =
      -(1 - p.val ^ 2) * ‖x‖ ^ 2 := by field_simp [hp0]
  rw [he]
  have hc : ((1 - p.val ^ 2) / Real.pi) ^ n =
      p.val ^ (2 * n) * ((Real.pi * (p.val ^ 2 / (1 - p.val ^ 2))) ^ n)⁻¹ := by
    rw [pow_mul, mul_pow, div_pow, div_pow, mul_inv_rev, inv_div]
    field_simp [hp0, hq, Real.pi_ne_zero]
  rw [hc]
  ring
