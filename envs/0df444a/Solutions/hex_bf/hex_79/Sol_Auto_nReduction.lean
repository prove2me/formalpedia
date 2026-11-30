-- Prove2me | solution 1 for Auto.nReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:32.316311+00:00
-- url     : https://prove2.me/submissions/58023193-d397-40d0-a21b-e074edf5fcb8

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d1.hex_7f.Thm_Auto_rhoKernelsReduction
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_02.hex_ea.Thm_Auto_aux_reduction_rho_l1_bound
public import Theorems.hex_76.hex_d0.Thm_Auto_aux_reduction_kernel_l1_bound
public import Theorems.hex_0b.hex_04.Thm_Auto_aux_reduction_diagonal_convolution_l1_bound
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) (h : ℕ) (j : ℤ) :
    MemW0 (reductionNKernel n D h j) ∧
      eLpNorm (reductionNKernel n D h j) 1 volume ≤ ENNReal.ofReal C_nReduction := by
  have hrho : MemW0 (rhoKernel n D.a h j) :=
    (rhoKernelsReduction hn D.a D.a_spaced h j).1
  have hN : MemW0 (reductionNKernel n D h j) := by
    have hconv := aux_memW0_convolutionAlong (D.kernel j) (D.kernel_memW0 j)
      (rhoKernel n D.a h j) hrho (1, 1)
    convert hconv using 1
    funext v
    apply integral_congr_ae
    filter_upwards [] with p
    rcases v with ⟨v₀, v₁⟩
    simp [smul_eq_mul, sub_eq_add_neg]
  have hM : (∫ v : RealPlane, ‖D.kernel j v‖) ≤ 80 :=
    aux_reduction_kernel_l1_bound D j
  have hR : (∫ p : ℝ, ‖rhoKernel n D.a h j p‖) ≤ 4 * C_rhoKernelsReduction := by
    simpa only [Real.norm_eq_abs] using aux_reduction_rho_l1_bound hn D h j
  have hRnonneg : 0 ≤ (∫ p : ℝ, ‖rhoKernel n D.a h j p‖) :=
    integral_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C_rhoKernelsReduction := aux_reduction_Crho_nonneg
  have hproduct :
      (∫ v : RealPlane, ‖D.kernel j v‖) *
          (∫ p : ℝ, ‖rhoKernel n D.a h j p‖) ≤
        (2 : ℝ) ^ (9 : ℕ) * C_rhoKernelsReduction := by
    calc
      (∫ v : RealPlane, ‖D.kernel j v‖) *
          (∫ p : ℝ, ‖rhoKernel n D.a h j p‖) ≤
          80 * (∫ p : ℝ, ‖rhoKernel n D.a h j p‖) :=
        mul_le_mul_of_nonneg_right hM hRnonneg
      _ ≤ 80 * (4 * C_rhoKernelsReduction) :=
        mul_le_mul_of_nonneg_left hR (by norm_num)
      _ = 320 * C_rhoKernelsReduction := by ring
      _ ≤ 512 * C_rhoKernelsReduction :=
        mul_le_mul_of_nonneg_right (by norm_num) hC
      _ = (2 : ℝ) ^ (9 : ℕ) * C_rhoKernelsReduction := by norm_num
  refine ⟨hN, ?_⟩
  have hconv := aux_reduction_diagonal_convolution_l1_bound (D.kernel j) (D.kernel_memW0 j)
    (rhoKernel n D.a h j) hrho
  calc
    eLpNorm (reductionNKernel n D h j) 1 volume =
        eLpNorm (fun v : RealPlane =>
          ∫ p : ℝ, D.kernel j (v.1 - p, v.2 - p) * rhoKernel n D.a h j p) 1 volume := by rfl
    _ ≤ ENNReal.ofReal ((∫ v : RealPlane, ‖D.kernel j v‖) *
          ∫ p : ℝ, ‖rhoKernel n D.a h j p‖) := hconv
    _ ≤ ENNReal.ofReal C_nReduction := by
      apply ENNReal.ofReal_le_ofReal
      simpa [C_nReduction] using hproduct
end Auto
