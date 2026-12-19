-- Prove2me | solution 1 for CVQKD.Fock.normalizedCoherent_norm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:00.849118+00:00
-- url     : https://prove2.me/submissions/f4134d93-3195-4e02-ad9a-8764f8311635

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Theorems.hex_22.hex_02.Thm_CVQKD_Fock_occupation_tsum_norm_sq

noncomputable section

section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/

open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

private theorem unnormalizedCoherent_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    ‖unnormalizedCoherent n A‖ ^ 2 = (normalizingDeterminant A)⁻¹ ^ n := by
  rw [unnormalizedCoherent, occupation_tsum_norm_sq coherentPairDegree _
    (coherentSector_pairDegree n · A) (hasSum_coherentSector_norm_sq n hn A hA).summable]
  exact (hasSum_coherentSector_norm_sq n hn A hA).tsum_eq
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

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : ‖normalizedCoherent n A‖ = 1 := by
  have hs : ‖normalizedCoherent n A‖ ^ 2 = 1 := by
    rw [normalizedCoherent, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      coherentPrefactor_sq n A hA, unnormalizedCoherent_norm_sq n hn A hA,
      ← mul_pow, mul_inv_cancel₀ (normalizingDeterminant_pos A hA).ne', one_pow]
  nlinarith [norm_nonneg (normalizedCoherent n A)]
