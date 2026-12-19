-- Prove2me | solution 1 for CVQKD.Fock.summable_mixed_kernelCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:28.562759+00:00
-- url     : https://prove2.me/submissions/0e587e58-a572-48d3-a6e7-f6c92cdf227f

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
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

theorem solution (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    Summable (kernelCoeff n (A.conjTranspose * B).trace (A.conjTranspose * B).det) := by
  let v : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k A, coherentSector_pairDegree n k A⟩
  let w : ∀ k, occupationDegreeSubspace (@coherentPairDegree n) k :=
    fun k => ⟨coherentSector n k B, coherentSector_pairDegree n k B⟩
  let f := sectorSeries v (hasSum_coherentSector_norm_sq n hn A hA).summable
  let g := sectorSeries w (hasSum_coherentSector_norm_sq n hn B hB).summable
  have h := lp.summable_inner (𝕜 := ℂ) f g
  change Summable (fun k => inner ℂ (coherentSector n k A) (coherentSector n k B)) at h
  simpa only [coherentSector_inner_kernelCoeff] using h
