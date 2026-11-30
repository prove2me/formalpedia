-- Prove2me | solution 1 for Auto.aux_phiJ_fourier_neg_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:19.862064+00:00
-- url     : https://prove2.me/submissions/22da1e45-0ea8-45b3-b8eb-7eb5cb858f6b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : ℝ → ℝ) (w : ℝ) :
    FourierTransform.fourier (fun u => (phi u : ℂ)) (-w) =
      (starRingEnd ℂ) (FourierTransform.fourier (fun u => (phi u : ℂ)) w) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  change (∫ v : ℝ, 𝐞 (-inner ℝ v (-w)) • (phi v : ℂ)) =
    ∫ v : ℝ, star (𝐞 (-inner ℝ v w) • (phi v : ℂ))
  apply integral_congr_ae
  filter_upwards [] with u
  rw [Circle.smul_def, Circle.smul_def, Real.fourierChar_apply,
    Real.fourierChar_apply]
  change Complex.exp (↑(2 * Real.pi * (-inner ℝ u (-w))) * Complex.I) * (phi u : ℂ) =
    (starRingEnd ℂ) (Complex.exp (↑(2 * Real.pi * (-inner ℝ u w)) * Complex.I) *
      (phi u : ℂ))
  rw [map_mul]
  congr 1
  · rw [← Complex.exp_conj]
    rw [inner_neg_right]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  · simp
end Auto
