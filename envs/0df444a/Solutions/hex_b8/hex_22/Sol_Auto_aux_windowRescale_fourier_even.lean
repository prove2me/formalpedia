-- Prove2me | solution 1 for Auto.aux_windowRescale_fourier_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:04.744341+00:00
-- url     : https://prove2.me/submissions/6c85790e-7af8-437c-b263-eb39e8ed8f92

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier
public import Theorems.hex_ac.hex_e7.Thm_Auto_aux_fourier_neg_conj_real

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi := by
  rw [aux_windowRescale_fourier t ht phi (-xi),
    aux_windowRescale_fourier t ht phi xi]
  rw [show t * -xi = -(t * xi) by ring, aux_fourier_neg_conj_real]
  rcases hwin.2.1 (t * xi) with ⟨r, hr, hEq⟩
  rw [hEq]
  simp
end Auto
