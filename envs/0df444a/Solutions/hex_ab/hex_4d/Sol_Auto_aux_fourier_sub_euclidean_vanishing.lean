-- Prove2me | solution 1 for Auto.aux_fourier_sub_euclidean_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:02.293128+00:00
-- url     : https://prove2.me/submissions/bcbe2890-2a47-409f-a464-0fa399153482

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (f g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hf : Integrable f) (hg : Integrable g) (xi : EuclideanSpace ℝ (Fin 2)) :
    FourierTransform.fourier (fun z => f z - g z) xi =
      FourierTransform.fourier f xi - FourierTransform.fourier g xi := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  calc
    (∫ z, 𝐞 (-⟪z, xi⟫) • (f z - g z)) =
        ∫ z, (𝐞 (-⟪z, xi⟫) • f z - 𝐞 (-⟪z, xi⟫) • g z) := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [smul_sub]
    _ = (∫ z, 𝐞 (-⟪z, xi⟫) • f z) -
        ∫ z, 𝐞 (-⟪z, xi⟫) • g z := by
          rw [integral_sub]
          · exact (Real.fourierIntegral_convergent_iff xi).mpr hf
          · exact (Real.fourierIntegral_convergent_iff xi).mpr hg
end Auto
