-- Prove2me | solution 1 for Auto.aux_finite_weightedCauchySchwarz_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:01:45.627175+00:00
-- url     : https://prove2.me/submissions/f4d44462-e877-4801-b621-54529b3186e2

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_78.hex_e8.Thm_Auto_aux_weightedCauchySchwarz
public import Theorems.hex_cd.hex_74.Thm_Auto_aux_weightedCauchySchwarz_square_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : ℕ)
    (r w A B : Fin J → α → ℝ)
    (hw : ∀ j x, 0 ≤ w j x)
    (hrw : ∀ j x, |r j x| ≤ w j x)
    (hA : ∀ j, MemLp (fun x => Real.sqrt (w j x) * A j x) 2 μ)
    (hB : ∀ j, MemLp (fun x => Real.sqrt (w j x) * B j x) 2 μ)
    (hrAB : ∀ j, Integrable (fun x => r j x * A j x * B j x) μ) :
    |∑ j, ∫ x, r j x * A j x * B j x ∂μ| ^ 2 ≤
      (∑ j, ∫ x, |Real.sqrt (w j x) * A j x| ^ (2 : ℝ) ∂μ) *
        (∑ j, ∫ x, |Real.sqrt (w j x) * B j x| ^ (2 : ℝ) ∂μ) := by
  let X : Fin J → ℝ := fun j =>
    ∫ x, |Real.sqrt (w j x) * A j x| ^ (2 : ℝ) ∂μ
  let Y : Fin J → ℝ := fun j =>
    ∫ x, |Real.sqrt (w j x) * B j x| ^ (2 : ℝ) ∂μ
  have hX (j : Fin J) : 0 ≤ X j := by
    apply integral_nonneg
    intro x
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hY (j : Fin J) : 0 ≤ Y j := by
    apply integral_nonneg
    intro x
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hAabs (j : Fin J) :
      MemLp (fun x => Real.sqrt (w j x) * |A j x|) 2 μ := by
    have hfun : (fun x => Real.sqrt (w j x) * |A j x|) =
        |(fun x => Real.sqrt (w j x) * A j x)| := by
      funext x
      simp only [Pi.abs_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hfun]
    exact (hA j).abs
  have hBabs (j : Fin J) :
      MemLp (fun x => Real.sqrt (w j x) * |B j x|) 2 μ := by
    have hfun : (fun x => Real.sqrt (w j x) * |B j x|) =
        |(fun x => Real.sqrt (w j x) * B j x)| := by
      funext x
      simp only [Pi.abs_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hfun]
    exact (hB j).abs
  have hWeightedInt (j : Fin J) :
      Integrable (fun x => w j x * |A j x| * |B j x|) μ := by
    have hprod := (hAabs j).integrable_mul (hBabs j)
    convert hprod using 1
    funext x
    calc
      w j x * |A j x| * |B j x| =
          (Real.sqrt (w j x) * Real.sqrt (w j x)) * |A j x| * |B j x| := by
        nth_rw 1 [← Real.mul_self_sqrt (hw j x)]
      _ = (Real.sqrt (w j x) * |A j x|) *
          (Real.sqrt (w j x) * |B j x|) := by ring
  have hOne (j : Fin J) :
      |∫ x, r j x * A j x * B j x ∂μ| ≤ Real.sqrt (X j) * Real.sqrt (Y j) := by
    have hdom :
        (∫ x, |r j x * A j x * B j x| ∂μ) ≤
          ∫ x, w j x * |A j x| * |B j x| ∂μ := by
      apply integral_mono
      · exact (hrAB j).abs
      · exact hWeightedInt j
      · intro x
        calc
          |r j x * A j x * B j x| = |r j x| * |A j x| * |B j x| := by
            rw [abs_mul, abs_mul]
          _ ≤ w j x * |A j x| * |B j x| := by
            calc
              |r j x| * |A j x| * |B j x| = |r j x| * (|A j x| * |B j x|) := by ring
              _ ≤ w j x * (|A j x| * |B j x|) :=
                mul_le_mul_of_nonneg_right (hrw j x) (by positivity)
              _ = w j x * |A j x| * |B j x| := by ring
    have hcs := aux_weightedCauchySchwarz μ (w j) (fun x => |A j x|)
      (fun x => |B j x|) (hw j) (hAabs j) (hBabs j)
    have hWeighted_nonneg : 0 ≤ ∫ x, w j x * |A j x| * |B j x| ∂μ := by
      apply integral_nonneg
      intro x
      exact mul_nonneg (mul_nonneg (hw j x) (abs_nonneg _)) (abs_nonneg _)
    calc
      |∫ x, r j x * A j x * B j x ∂μ| ≤
          ∫ x, |r j x * A j x * B j x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, w j x * |A j x| * |B j x| ∂μ := hdom
      _ = |∫ x, w j x * |A j x| * |B j x| ∂μ| := (abs_of_nonneg hWeighted_nonneg).symm
      _ ≤ (∫ x, |(Real.sqrt (w j x) * |A j x|)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, |(Real.sqrt (w j x) * |B j x|)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hcs
      _ = Real.sqrt (X j) * Real.sqrt (Y j) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        congr 2 <;> apply integral_congr_ae <;> filter_upwards [] with x <;>
          simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum :
      |∑ j, ∫ x, r j x * A j x * B j x ∂μ| ≤
        ∑ j, Real.sqrt (X j) * Real.sqrt (Y j) := by
    calc
      |∑ j, ∫ x, r j x * A j x * B j x ∂μ| ≤
          ∑ j, |∫ x, r j x * A j x * B j x ∂μ| := by
        simpa using Finset.abs_sum_le_sum_abs
          (fun j : Fin J => ∫ x, r j x * A j x * B j x ∂μ) Finset.univ
      _ ≤ ∑ j, Real.sqrt (X j) * Real.sqrt (Y j) := by
        apply Finset.sum_le_sum
        intro j _
        exact hOne j
  have hsum_nonneg : 0 ≤ ∑ j, Real.sqrt (X j) * Real.sqrt (Y j) := by
    positivity
  have hfinite :
      |∑ j, Real.sqrt (X j) * Real.sqrt (Y j)| ^ 2 ≤
        (∑ j, (Real.sqrt (X j)) ^ 2) * (∑ j, (Real.sqrt (Y j)) ^ 2) := by
    apply aux_weightedCauchySchwarz_square_bound
    · positivity
    · positivity
    simpa [abs_of_nonneg hsum_nonneg] using
      (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j : Fin J => Real.sqrt (X j)) (fun j : Fin J => Real.sqrt (Y j)))
  calc
    |∑ j, ∫ x, r j x * A j x * B j x ∂μ| ^ 2 ≤
        (∑ j, Real.sqrt (X j) * Real.sqrt (Y j)) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) hsum_nonneg).mpr hsum
    _ = |∑ j, Real.sqrt (X j) * Real.sqrt (Y j)| ^ 2 := by
      rw [abs_of_nonneg hsum_nonneg]
    _ ≤ (∑ j, (Real.sqrt (X j)) ^ 2) * (∑ j, (Real.sqrt (Y j)) ^ 2) := hfinite
    _ = (∑ j, X j) * (∑ j, Y j) := by
      rw [Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (hX j)),
        Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (hY j))]
    _ = _ := by rfl
end Auto
