-- Prove2me | solution 1 for CVQKD.Fock.phase_self_mul_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:27.983979+00:00
-- url     : https://prove2.me/submissions/5e0791e7-3258-4d53-bacc-a1d51885b82e

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail

noncomputable section

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem solution (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    (z • A) * (z • A).conjTranspose = A * A.conjTranspose := by
  have hzz : star z * z = 1 := by
    change (starRingEnd ℂ z) * z = 1
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, hz]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hzz, one_smul]
