-- Prove2me | solution 1 for CVQKD.Fock.unnormalizedCoherent_inner
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:41.908042+00:00
-- url     : https://prove2.me/submissions/5180021e-8263-4ba9-8f99-7060cb9180a7

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Theorems.hex_d7.hex_0b.Thm_CVQKD_FockKernelSeries_tsum_kernelCoeff_eq
import Theorems.hex_57.hex_cf.Thm_CVQKD_Fock_summable_mixed_kernelCoeff
import Theorems.hex_ef.hex_48.Thm_CVQKD_Fock_unnormalizedCoherent_inner_series

noncomputable section

section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/

open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

private theorem determinant_one_sub (A : ParameterMatrix) :
    (1 - A).det = 1 - A.trace + A.det := by
  have h := Matrix.eval_charpoly A 1
  rw [Matrix.charpoly_fin_two] at h
  simpa using h.symm
end CVQKD.Fock
end

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem solution (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    inner ℂ (unnormalizedCoherent n A) (unnormalizedCoherent n B) =
      (1 - A.conjTranspose * B).det⁻¹ ^ n := by
  rw [unnormalizedCoherent_inner_series n hn A B hA hB]
  simp_rw [coherentSector_inner_kernelCoeff]
  rw [tsum_kernelCoeff_eq (summable_mixed_kernelCoeff n hn A B hA hB),
    determinant_one_sub]
