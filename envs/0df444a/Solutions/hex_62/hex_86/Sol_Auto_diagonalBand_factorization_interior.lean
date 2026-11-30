-- Prove2me | solution 1 for Auto.diagonalBand_factorization_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:35.183146+00:00
-- url     : https://prove2.me/submissions/bfa0a709-157e-4494-beb4-fb213ebf4f55

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_d7.hex_54.Thm_Auto_reduction_rho_sigma_reconstruct
public import Theorems.hex_ec.hex_4a.Thm_Auto_aux_diagonalConvolution_assoc
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    aux_diagonalBandKernel D.kernel D.a h j =
      fun v => ∫ p : ℝ,
        reductionNKernel n D h j (v.1 - p, v.2 - p) * reductionSigma D h j p := by
  have hn' : 2 ≤ n := by omega
  have hrho : MemW0 (rhoKernel n D.a h j) :=
    (rhoKernelsReduction hn' D.a D.a_spaced h j).1
  have hsigma : MemW0 (reductionSigma D h j) := by
    simpa [reductionSigma] using squareRootGaussianDifference_memW0
      (smul_mem_A D.a_spaced (by positivity)) j
  funext v
  unfold aux_diagonalBandKernel aux_diagonalConvolution reductionNKernel
  rw [aux_diagonalConvolution_assoc (D.kernel j) (rhoKernel n D.a h j)
    (reductionSigma D h j) (D.kernel_memW0 j) hrho hsigma v]
  rw [reduction_rho_sigma_reconstruct hn D h j]
end Auto
