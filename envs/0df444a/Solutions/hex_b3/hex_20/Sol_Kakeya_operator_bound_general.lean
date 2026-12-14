-- Prove2me | solution 1 for Kakeya.operator_bound_general
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:01:57.697308+00:00
-- url     : https://prove2.me/submissions/d8607d2f-d5ef-4c82-8367-8a6b645315f7

/-
Kakeya/SecondMoment.lean

The abstract "second moment" (Cauchy–Schwarz) engine behind Córdoba's quantitative
form of the planar Kakeya theorem.  If `T : ι → Set α` is a finite family of measurable
sets in a measure space, then

  (∑ i, μ (T i)) ^ 2 ≤ (∑ i, ∑ j, μ (T i ∩ T j)) * μ (⋃ i, T i).

Feeding the pairwise intersection bounds for thin tubes into this inequality yields the
lower bound `|⋃ T_i| ≳ 1 / log (1/δ)`.
-/
import Mathlib
import Theorems.hex_e8.hex_09.Thm_Kakeya_schur_test_ennreal

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Finset

namespace Kakeya

/-- rpow arithmetic: passing from the Cauchy–Schwarz pairing to a squared bound. -/
lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]
  norm_num

lemma rpow_half_mul_self (a b : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a * b := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), rpow_half_sq, rpow_half_sq]

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Finset

open Kakeya



theorem solution {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : ι → Set α) (hT : ∀ i, MeasurableSet (T i)) (S : Set α)
    (hS : MeasurableSet S) (M : ℝ≥0∞) (hM : ∀ i, ∑ j, μ (T i ∩ T j) ≤ M) :
    ∑ i, (μ (T i ∩ S)) ^ 2 ≤ 2 * M * μ S := by
  classical
  set w : ι → ℝ≥0∞ := fun i => μ (T i ∩ S) with hw
  set F : α → ℝ≥0∞ := ∑ i, (fun x => w i * (T i).indicator (fun _ => (1 : ℝ≥0∞)) x) with hF
  have hF_meas : AEMeasurable F μ := by
    rw [hF]
    exact Finset.aemeasurable_sum _ (fun i _ =>
      (measurable_const.mul (measurable_const.indicator (hT i))).aemeasurable)
  -- the pairing identity
  have hSint : ∫⁻ x in S, F x ∂μ = ∑ i, w i ^ 2 := by
    have hpt : ∀ x, S.indicator F x
        = ∑ i, (fun y => w i * ((T i ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) y)) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, hF]
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hy : x ∈ T i
        · rw [Set.indicator_of_mem hy,
            Set.indicator_of_mem (show x ∈ T i ∩ S from ⟨hy, hx⟩), mul_one]
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show x ∉ T i ∩ S from fun h => hy h.1), mul_zero]
      · rw [Set.indicator_of_notMem hx]
        have hz : ∀ i, (T i ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := fun i =>
          Set.indicator_of_notMem (s := T i ∩ S) (f := fun _ => (1 : ℝ≥0∞))
            (show x ∉ T i ∩ S from fun h => hx h.2)
        simp [hz]
    calc ∫⁻ x in S, F x ∂μ
        = ∫⁻ x, S.indicator F x ∂μ := (lintegral_indicator hS F).symm
      _ = ∑ i, ∫⁻ x, (fun y => w i *
            ((T i ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) y)) x ∂μ := by
            rw [lintegral_congr_ae (Filter.Eventually.of_forall hpt), lintegral_finsetSum]
            exact fun i _ => measurable_const.mul
              (measurable_const.indicator (hT i |>.inter hS))
      _ = ∑ i, w i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only []
            rw [lintegral_const_mul (w i) (measurable_const.indicator (hT i |>.inter hS)),
              lintegral_indicator (hT i |>.inter hS), setLIntegral_one]
            ring
  -- the square
  have hFsq : ∫⁻ x, (F x) ^ (2 : ℝ) ∂μ
      = ∑ i, ∑ j, w i * w j * μ (T i ∩ T j) := by
    have hpt : ∀ x, (F x) ^ (2 : ℝ) = ∑ i, ∑ j, w i * w j *
        (T i ∩ T j).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      rw [hF]
      simp only [Finset.sum_apply]
      rw [ENNReal.rpow_two, pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : x ∈ T i <;> by_cases h2 : x ∈ T j <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff, h1, h2]
    calc ∫⁻ x, (F x) ^ (2 : ℝ) ∂μ
        = ∑ i, ∫⁻ x, ∑ j, w i * w j *
            (T i ∩ T j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
            rw [lintegral_congr_ae (Filter.Eventually.of_forall hpt), lintegral_finsetSum]
            exact fun i _ => Finset.measurable_sum _ (fun j _ =>
              measurable_const.mul (measurable_const.indicator (hT i |>.inter (hT j))))
      _ = ∑ i, ∑ j, ∫⁻ x, w i * w j *
            (T i ∩ T j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_finsetSum]
            exact fun j _ => measurable_const.mul
              (measurable_const.indicator (hT i |>.inter (hT j)))
      _ = ∑ i, ∑ j, w i * w j * μ (T i ∩ T j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [lintegral_const_mul (w i * w j)
              (measurable_const.indicator (hT i |>.inter (hT j))),
              lintegral_indicator (hT i |>.inter (hT j)), setLIntegral_one]
  have hχ : ∫⁻ x, (S.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ) ∂μ = μ S := by
    have hpt : ∀ x, (S.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ)
        = S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, ENNReal.one_rpow]
      · rw [Set.indicator_of_notMem hx,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [lintegral_congr_ae (Filter.Eventually.of_forall hpt),
      lintegral_indicator hS, setLIntegral_one]
  have hmul : ∫⁻ x, F x * S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = ∫⁻ x in S, F x ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx (f := fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_mem hx (f := F), mul_one]
    · rw [Set.indicator_of_notMem hx (f := fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_notMem hx (f := F), mul_zero]
  have hschur : ∑ i, ∑ j, w i * w j * μ (T i ∩ T j) ≤ 2 * M * ∑ i, w i ^ 2 :=
    schur_test_ennreal (fun i j => by rw [inter_comm]) hM w
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hSmeas : AEMeasurable (S.indicator (fun _ => (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator hS).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas hSmeas
  simp only [Pi.mul_apply] at hholder
  rw [hmul, hSint, hFsq, hχ] at hholder
  have hstep : ∑ i, w i ^ 2 ≤ (2 * M * ∑ i, w i ^ 2) ^ (1 / 2 : ℝ) * (μ S) ^ (1 / 2 : ℝ) := by
    refine hholder.trans ?_
    gcongr
  have hsq : (∑ i, w i ^ 2) ^ (2 : ℝ) ≤ (2 * M * ∑ i, w i ^ 2) * μ S := by
    calc (∑ i, w i ^ 2) ^ (2 : ℝ)
        ≤ ((2 * M * ∑ i, w i ^ 2) ^ (1 / 2 : ℝ) * (μ S) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hstep (by norm_num)
      _ = (2 * M * ∑ i, w i ^ 2) * μ S := rpow_half_mul_self _ _
  rw [ENNReal.rpow_two, pow_two] at hsq
  have hcomm : (2 * M * ∑ i, w i ^ 2) * μ S = (∑ i, w i ^ 2) * (2 * M * μ S) := by ring
  rw [hcomm] at hsq
  by_cases hMtop : M = ⊤
  · rw [hMtop]
    by_cases hS0 : μ S = 0
    · have hzw : ∀ i, μ (T i ∩ S) = 0 := fun i =>
        le_antisymm ((measure_mono inter_subset_right).trans (le_of_eq hS0)) bot_le
      rw [show ∑ i, (μ (T i ∩ S)) ^ 2 = 0 by simp [hzw]]
      exact bot_le
    · rw [ENNReal.mul_top (show (2 : ℝ≥0∞) ≠ 0 by norm_num), ENNReal.top_mul hS0]
      exact le_top
  · have hwle : ∀ i, w i ≤ M := fun i =>
      calc w i = μ (T i ∩ S) := rfl
        _ ≤ μ (T i) := measure_mono inter_subset_left
        _ = μ (T i ∩ T i) := by rw [Set.inter_self]
        _ ≤ ∑ j, μ (T i ∩ T j) :=
            Finset.single_le_sum (f := fun j => μ (T i ∩ T j)) (fun j _ => bot_le)
              (Finset.mem_univ i)
        _ ≤ M := hM i
    have htop : ∑ i, w i ^ 2 ≠ ⊤ := by
      rw [ENNReal.sum_ne_top]
      intro i _
      exact ENNReal.pow_ne_top fun hwi => hMtop (top_le_iff.mp (hwi ▸ hwle i))
    rcases eq_or_ne (∑ i, w i ^ 2) 0 with h0 | h0
    · have hz : ∑ i, (μ (T i ∩ S)) ^ 2 = 0 := by simpa only [hw] using h0
      rw [hz]
      exact bot_le
    · have h := (ENNReal.mul_le_mul_iff_right h0 htop).mp hsq
      simpa only [hw] using h
