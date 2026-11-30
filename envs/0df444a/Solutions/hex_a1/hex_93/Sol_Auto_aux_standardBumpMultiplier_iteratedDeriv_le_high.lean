-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_iteratedDeriv_le_high
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:49.744562+00:00
-- url     : https://prove2.me/submissions/0015f247-18ff-466d-8947-a8c4760c4f4c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_36.hex_02.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_support
public import Theorems.hex_cf.hex_e7.Thm_Auto_aux_standardBumpMultiplier_contDiff
public import Theorems.hex_e5.hex_91.Thm_Auto_aux_standardBumpMultiplier_leibnizTerm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N : ℕ) (hN : 3 ≤ N) (xi : ℝ) :
    ‖iteratedDeriv N
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m N := by
  let P : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m
  let H : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
  change ‖iteratedDeriv N (P * H) xi‖ ≤ C_standardBumpPropertiesTilde m N
  have hP : ContDiffAt ℝ N P xi := by
    apply (aux_standardBumpMultiplier_contDiff m).contDiffAt.of_le
    exact WithTop.coe_le_coe.mpr le_top
  have hH : ContDiffAt ℝ N H xi := by
    apply aux_standardBumpComplex_fourier_contDiff.contDiffAt.of_le
    exact WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_mul hP hH]
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · have hxiabs : |xi| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hxi.1, hxi.2]
    calc
      ‖∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) *
          iteratedDeriv i P xi * iteratedDeriv (N - i) H xi‖ ≤
          ∑ i ∈ Finset.range (N + 1), ‖(N.choose i : ℂ) *
            iteratedDeriv i P xi * iteratedDeriv (N - i) H xi‖ := by
        exact norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 4 * N) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact aux_standardBumpMultiplier_leibnizTerm m N i hN hiN xi hxiabs
      _ = (2 : ℝ) ^ N * (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 4 * N) := by
        rw [← Finset.sum_mul]
        congr 1
        norm_cast
        exact Nat.sum_range_choose N
      _ = C_standardBumpPropertiesTilde m N := by
        rw [C_standardBumpPropertiesTilde, ← pow_add]
        congr 1
        omega
  · have hzero (k : ℕ) : iteratedDeriv k H xi = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      exact hxi (aux_standardBump_fourier_iteratedDeriv_support k (subset_closure hmem))
    have hC : 0 ≤ C_standardBumpPropertiesTilde m N := by
      rw [C_standardBumpPropertiesTilde]
      positivity
    simpa [hzero] using hC
end Auto
