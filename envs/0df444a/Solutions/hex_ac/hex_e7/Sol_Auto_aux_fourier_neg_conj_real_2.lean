-- Prove2me | solution 2 for Auto.aux_fourier_neg_conj_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:09:18.294385+00:00
-- url     : https://prove2.me/submissions/841dbaa0-15f7-4df1-97f9-11e2f7b25a6a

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
