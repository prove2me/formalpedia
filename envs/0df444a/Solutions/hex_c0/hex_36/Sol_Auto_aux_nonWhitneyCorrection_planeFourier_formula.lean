-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrection_planeFourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:20.380351+00:00
-- url     : https://prove2.me/submissions/8e9e69d2-f0f2-4c43-8015-983e2e9cb331

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_83.hex_47.Thm_Auto_aux_planeFourier_nonWhitneyCorrection
public import Theorems.hex_a4.hex_ef.Thm_Auto_aux_nonWhitneyCorrection_eq_tensor_form
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (j : ℤ) (xi : EuclideanSpace ℝ (Fin 2)) :
    aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j) xi =
      FourierTransform.fourier (fun x : ℝ =>
          ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ))
          (xi 0) *
        FourierTransform.fourier (fun x : ℝ =>
          ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ))
          (xi 1) +
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi0 (a j) x : ℂ))
          (xi 0) *
        FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi0 (a j) x : ℂ))
          (xi 1) -
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi0 (a (j - 1)) x : ℂ))
          (xi 0) *
        FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi0 (a (j - 1)) x : ℂ))
          (xi 1) := by
  let f : ℝ → ℝ := fun x => aux_windowRescale phi0 (a (j - 1)) x -
    aux_windowRescale phi1 (a j) x
  let g : ℝ → ℝ := aux_windowRescale phi0 (a j)
  let h : ℝ → ℝ := aux_windowRescale phi0 (a (j - 1))
  have hs : 0 < a (j - 1) := aux_spacedSequence_pos ha _
  have ht : 0 < a j := aux_spacedSequence_pos ha _
  have hf : MemW0 f := by
    dsimp [f]
    exact aux_memW0_sub (aux_windowRescale_memW0 phi0 hs)
      (aux_windowRescale_memW0 phi1 ht)
  have hg : MemW0 g := by
    dsimp [g]
    exact aux_windowRescale_memW0 phi0 ht
  have hh : MemW0 h := by
    dsimp [h]
    exact aux_windowRescale_memW0 phi0 hs
  rw [aux_nonWhitneyCorrection_eq_tensor_form]
  simpa [f, g, h] using
    aux_planeFourier_nonWhitneyCorrection f g h hf hg hh xi
end Auto
