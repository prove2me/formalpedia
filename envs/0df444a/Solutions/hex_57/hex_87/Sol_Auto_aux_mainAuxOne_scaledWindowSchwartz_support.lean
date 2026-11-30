-- Prove2me | solution 1 for Auto.aux_mainAuxOne_scaledWindowSchwartz_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:26.236904+00:00
-- url     : https://prove2.me/submissions/ae58dfd1-be22-4362-b672-8f00d478e5a1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d3.hex_9b.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryHypotheses psi) (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
    Function.support
      (FourierTransform.fourier
        (fun x : ℝ => (aux_mainAuxOne_scaledWindowSchwartz psi t
          (lt_of_lt_of_le zero_lt_one ht.1) x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) := by
  rcases hpsi with ⟨hsupp, hderiv⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  intro xi hxi
  have hne := Function.mem_support.mp hxi
  rw [aux_mainAuxOne_scaledWindowSchwartz_fourier psi t htpos xi] at hne
  have hbase : FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi) ≠ 0 := by
    exact (mul_ne_zero_iff.mp hne).2
  have hmem := hsupp (Function.mem_support.mpr hbase)
  unfold Auto.aux_annulusOne at hmem ⊢
  change 1 / ((2 : ℝ) ^ 2) ≤ |t * xi| ∧ |t * xi| ≤ (2 : ℝ) ^ 2 * 1 at hmem
  change 1 / ((2 : ℝ) ^ 3) ≤ |xi| ∧ |xi| ≤ (2 : ℝ) ^ 3 * 1
  rw [abs_mul, abs_of_pos htpos] at hmem
  norm_num at hmem ⊢
  constructor
  · have hmul : t * |xi| ≤ 2 * |xi| :=
      mul_le_mul_of_nonneg_right ht.2 (abs_nonneg xi)
    linarith [hmem.1.trans hmul]
  · calc
      |xi| = 1 * |xi| := by ring
      _ ≤ t * |xi| := mul_le_mul_of_nonneg_right ht.1 (abs_nonneg xi)
      _ ≤ 4 := hmem.2
      _ ≤ 8 := by norm_num
end Auto
