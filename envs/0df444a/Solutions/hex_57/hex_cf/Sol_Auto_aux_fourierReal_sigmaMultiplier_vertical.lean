-- Prove2me | solution 1 for Auto.aux_fourierReal_sigmaMultiplier_vertical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:25.629161+00:00
-- url     : https://prove2.me/submissions/8fccacbe-a6ff-4326-a2c6-4279883752ec

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_53.hex_1b.Thm_Auto_aux_squareRootGaussianDifference_fourier
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (u : ℝ) :
    aux_fourierReal (sigmaMultiplier γ ι i j) u =
      (Real.sqrt (Auto.gaussian
        (γ.scales i 1 (j + ι.1.2 - 1) * u) -
        Auto.gaussian (γ.scales i 1 (j + ι.1.2) * u)) : ℂ) := by
  rw [sigmaMultiplier, dif_pos hzero]
  convert aux_squareRootGaussianDifference_fourier
    (shift_mem_A (γ.scales_spaced i 1) ι.1.2) j u using 1; ring_nf
end Auto
