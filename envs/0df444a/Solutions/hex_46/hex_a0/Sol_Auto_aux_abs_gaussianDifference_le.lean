-- Prove2me | solution 1 for Auto.aux_abs_gaussianDifference_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:17.263443+00:00
-- url     : https://prove2.me/submissions/caf9d9d8-b9ff-4fbd-836b-fddee31bffb0

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f9.hex_fd.Thm_Auto_aux_gammaGaussian_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    |gaussianDifference γ i j v| ≤
      gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by
  unfold gaussianDifference
  calc
    |gammaGaussian γ i (j - 1) v - gammaGaussian γ i j v| ≤
        |gammaGaussian γ i (j - 1) v| + |gammaGaussian γ i j v| := by
          simpa using (abs_sub_le (gammaGaussian γ i (j - 1) v) 0
            (gammaGaussian γ i j v))
    _ = gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by
      rw [abs_of_nonneg (aux_gammaGaussian_nonneg γ i (j - 1) v),
        abs_of_nonneg (aux_gammaGaussian_nonneg γ i j v)]
end Auto
