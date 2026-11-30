-- Prove2me | solution 1 for Auto.fourierTransformWindow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:10:37.877781+00:00
-- url     : https://prove2.me/submissions/9d6d182d-ab30-47fa-a84e-b16852c9f802

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
public import Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
public import Theorems.hex_e2.hex_35.Thm_Auto_aux_windowRescale_fourier
public import Theorems.hex_d1.hex_36.Thm_Auto_aux_window_square_fourier_algebra
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (j : ℤ) (xi : ℝ) :
    FourierTransform.fourier
        (fun x : ℝ =>
          (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ)) xi ^ 2 =
      FourierTransform.fourier
          (fun x : ℝ => (aux_windowRescale phi0 (a (j - 1)) x : ℂ)) xi ^ 2 -
        FourierTransform.fourier
          (fun x : ℝ => (aux_windowRescale phi0 (a j) x : ℂ)) xi ^ 2 := by
  have hs : 0 < a (j - 1) := aux_spacedSequence_pos ha _
  have ht : 0 < a j := aux_spacedSequence_pos ha _
  have hscale : 2 * a (j - 1) ≤ a j := by
    convert (ha (j - 1)).2 using 1; ring_nf
  have hres0 : Integrable (aux_windowRescale phi0 (a (j - 1))) :=
    aux_windowRescale_integrable phi0 _ hs
  have hres1 : Integrable (aux_windowRescale phi1 (a j)) :=
    aux_windowRescale_integrable phi1 _ ht
  have hcross :
      FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ)) (a (j - 1) * xi) *
        FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) (a j * xi) =
      FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) (a j * xi) := by
    by_cases hzero : FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) (a j * xi) = 0
    · rw [hzero, mul_zero]
    · have hmem : a j * xi ∈
          Function.support (FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))) :=
        Function.mem_support.mpr hzero
      have hbound : a j * xi ∈ Set.Icc (-1 : ℝ) 1 := hpair.2.1.2.2.1 hmem
      have hhalf : |a (j - 1) * xi| ≤ 1 / 2 := by
        have hcoef : a (j - 1) ≤ a j / 2 := by linarith
        have hlarge : |a j * xi| ≤ 1 := abs_le.mpr hbound
        calc
          |a (j - 1) * xi| = a (j - 1) * |xi| := by
            rw [abs_mul, abs_of_pos hs]
          _ ≤ (a j / 2) * |xi| :=
            mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |a j * xi| := by
            rw [abs_mul, abs_of_pos ht]
            ring
          _ ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlarge (by norm_num)
          _ = 1 / 2 := by ring
      have hunit : FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
          (a (j - 1) * xi) = 1 :=
        hpair.1.2.2.2.1 _ (abs_le.mp hhalf)
      rw [hunit, one_mul]
  have hcast : (fun x : ℝ =>
      (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ)) =
      (fun x : ℝ =>
        ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ)) := by
    funext x
    push_cast
    rfl
  rw [hcast, aux_fourier_sub_of_integrable _ _ hres0 hres1 xi,
    aux_windowRescale_fourier _ hs phi0 xi,
    aux_windowRescale_fourier _ ht phi1 xi,
    aux_windowRescale_fourier _ ht phi0 xi]
  exact aux_window_square_fourier_algebra _ _ _ hcross (hpair.2.2 _)
end Auto
