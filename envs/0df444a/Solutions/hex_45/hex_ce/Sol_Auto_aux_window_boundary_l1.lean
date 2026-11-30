-- Prove2me | solution 1 for Auto.aux_window_boundary_l1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:12:32.371589+00:00
-- url     : https://prove2.me/submissions/b843d315-c5b8-43bf-819d-f44883057686

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_d2.hex_4d.Thm_Auto_eLpNorm_liftPlaneKernel
public import Theorems.hex_3b.hex_6f.Thm_Auto_aux_windowRescale_l1_bound
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hwin : cnWindow C_uniPair N_uniPair phi) {t : ℝ} (ht : 0 < t) :
    eLpNorm (aux_liftPlaneKernel (tensorSquare (aux_windowRescale phi t))) 1 volume ≤
      ENNReal.ofReal (256 * C_uniPair ^ 2) := by
  let f : ℝ → ℝ := aux_windowRescale phi t
  have hf : MemW0 f := by
    dsimp [f]
    exact aux_windowRescale_memW0 phi ht
  have hT : MemW0 (tensorSquare f) := aux_memW0_tensorSquare f hf
  have hTint : Integrable (tensorSquare f) := aux_memW0_integrable_of_addHaar hT
  have hL1 : (∫ x : ℝ, ‖f x‖) ≤ 16 * C_uniPair := by
    dsimp [f]
    exact aux_windowRescale_l1_bound phi hwin ht
  have hprodint : (∫ v : RealPlane, ‖tensorSquare f v‖) ≤ 256 * C_uniPair ^ 2 := by
    have hI0 : 0 ≤ ∫ x : ℝ, ‖f x‖ := integral_nonneg fun x => norm_nonneg _
    have hC0 : 0 ≤ 16 * C_uniPair := by norm_num [C_uniPair]
    calc
      (∫ v : RealPlane, ‖tensorSquare f v‖) =
          ∫ v : ℝ × ℝ, ‖f v.1‖ * ‖f v.2‖ := by
        congr 1
        funext v
        simp only [tensorSquare, norm_mul]
      _ = (∫ x : ℝ, ‖f x‖) * ∫ y : ℝ, ‖f y‖ := by
        simpa only [Measure.volume_eq_prod] using
          integral_prod_mul (fun x : ℝ => ‖f x‖) (fun y : ℝ => ‖f y‖)
      _ ≤ (16 * C_uniPair) * (16 * C_uniPair) :=
        mul_le_mul hL1 hL1 hI0 hC0
      _ = 256 * C_uniPair ^ 2 := by ring
  calc
    eLpNorm (aux_liftPlaneKernel (tensorSquare f)) 1 volume =
        eLpNorm (tensorSquare f) 1 volume := eLpNorm_liftPlaneKernel _ hT
    _ ≤ ENNReal.ofReal (256 * C_uniPair ^ 2) :=
      aux_eLpNorm_one_le_of_integral_norm_le hTint hprodint
end Auto
