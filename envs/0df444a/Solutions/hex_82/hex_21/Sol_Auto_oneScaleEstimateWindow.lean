-- Prove2me | solution 1 for Auto.oneScaleEstimateWindow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:31.467376+00:00
-- url     : https://prove2.me/submissions/942cb21f-ec73-4a9e-ab5b-69dc6285787b

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_45.hex_ce.Thm_Auto_aux_window_boundary_l1
public import Theorems.hex_45.hex_27.Thm_Auto_aux_oneScale_telescope
public import Theorems.hex_ec.hex_86.Thm_Auto_aux_kernelSequenceSeminorm_le_of_telescope
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_oneScaleWindowSequence phi0 a) ≤ ENNReal.ofReal C_oneScaleEstimateWindow := by
  let B : ℤ → MKernel 1 := fun j =>
    aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi0 (a j)))
  have hB : ∀ j, MemW0 (B j) := by
    intro j
    dsimp [B]
    exact liftPlaneKernel_memW0 _
      (aux_memW0_tensorSquare _ (aux_windowRescale_memW0 phi0 (ha j).1))
  have hBnorm : ∀ j, eLpNorm (B j) 1 volume ≤
      ENNReal.ofReal (256 * C_uniPair ^ 2) := by
    intro j
    dsimp [B]
    exact aux_window_boundary_l1 phi0 hpair.1 (ha j).1
  have htel : ∀ J y, (∑ j ∈ Finset.range J,
      aux_oneScaleWindowSequence phi0 a (j : ℤ) y) =
      B (-1) y - B ((J : ℤ) - 1) y := by
    intro J y
    simpa only [B] using aux_oneScale_telescope phi0 a J y
  have hmain := aux_kernelSequenceSeminorm_le_of_telescope
    (n := n) (k := 1) (by omega) (by omega) (256 * C_uniPair ^ 2)
    (by norm_num [C_uniPair]) B (aux_oneScaleWindowSequence phi0 a) hB hBnorm htel
  calc
    kernelSequenceSeminorm n 1 (by omega) (by omega)
        (aux_oneScaleWindowSequence phi0 a) ≤
        ENNReal.ofReal (2 * (256 * C_uniPair ^ 2)) := hmain
    _ = ENNReal.ofReal C_oneScaleEstimateWindow := by
      congr 1
      unfold C_oneScaleEstimateWindow
      ring
end Auto
