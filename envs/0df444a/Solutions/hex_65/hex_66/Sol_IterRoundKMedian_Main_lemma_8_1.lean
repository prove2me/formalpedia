-- Prove2me | solution 1 for IterRoundKMedian.Main.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:22:39.380767+00:00
-- url     : https://prove2.me/submissions/b050b69f-9d02-4c73-805f-3cbbd9639d5e

import Mathlib
import Definitions.hex_44.hex_b9.Def_IterRoundKMedian_Main_Combination
import Definitions.hex_3c.hex_fa.Def_IterRoundKMedian_Main_ClientProfile

open IterRoundKMedian.Main
open MeasureTheory

namespace P2MHelper81
open Combination

lemma uStar_root : a * uStar ^ 2 + b * uStar - c = 0 := by
  have he := Real.exp_one_gt_d9
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := by
    unfold c; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have ha : 0 < a := by unfold a; norm_num
  set s := Real.sqrt (b ^ 2 + 4 * a * c) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt (by positivity)
  have hpos : 0 < b + s := by linarith
  unfold uStar
  rw [← hs]
  field_simp
  nlinarith [hs2]

lemma uStar_pos : 0 < uStar := by
  have he := Real.exp_one_gt_d9
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := by
    unfold c; rw [sub_pos, div_lt_one (by linarith)]; linarith
  unfold uStar; positivity

lemma e_bounds : (363916618873 / 133877442384 : ℝ) - 1/10^20 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ 363916618873 / 133877442384 + 1/10^20 := by
  have := Real.exp_one_near_20
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

lemma uStar_bounds : (0.04343609547074943 : ℝ) < uStar ∧ uStar < 0.04343609547074944 := by
  obtain ⟨h1, h2⟩ := e_bounds
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  set x := 1 / Real.exp 1 with hx
  have hxl : 1 / ((363916618873 / 133877442384 : ℝ) + 1/10^20) ≤ x :=
    one_div_le_one_div_of_le hepos h2
  have hxu : x ≤ 1 / ((363916618873 / 133877442384 : ℝ) - 1/10^20) :=
    one_div_le_one_div_of_le (by norm_num) h1
  norm_num at hxl hxu
  have hbx : b = Real.sqrt (90 * x) := by
    unfold b; rw [hx]; ring_nf
  have hcx : c = 1 - 2 * x := by unfold c; rw [hx]; ring
  have hr := uStar_root
  have hu := uStar_pos
  have ha : a = 91/12 := rfl
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 90 * x := by rw [hbx]; exact Real.sq_sqrt (by positivity)
  constructor
  · -- h(L) < 0
    set L : ℝ := 0.04343609547074943
    have hbL : b * L < 1 - 2 * x - a * L ^ 2 := by
      have hpos : 0 < 1 - 2 * x - a * L ^ 2 := by rw [ha]; norm_num [L]; linarith
      have : (b * L) ^ 2 < (1 - 2 * x - a * L ^ 2) ^ 2 := by
        rw [mul_pow, hb2, ha]; norm_num [L]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hpos.le this
    by_contra hcon
    push Not at hcon
    have h1 : a * uStar ^ 2 ≤ a * L ^ 2 := by
      rw [ha]; have := pow_le_pow_left₀ hu.le hcon 2; exact mul_le_mul_of_nonneg_left this (by norm_num)
    have h2 : b * uStar ≤ b * L := mul_le_mul_of_nonneg_left hcon hb0
    rw [hcx] at hr; linarith
  · set U : ℝ := 0.04343609547074944
    have hbU : 1 - 2 * x - a * U ^ 2 < b * U := by
      have hpos : 0 < 1 - 2 * x - a * U ^ 2 := by rw [ha]; norm_num [U]; linarith
      have : (1 - 2 * x - a * U ^ 2) ^ 2 < (b * U) ^ 2 := by
        rw [mul_pow, hb2, ha]; norm_num [U]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    by_contra hcon
    push Not at hcon
    have h1 : a * U ^ 2 ≤ a * uStar ^ 2 := by
      rw [ha]; have := pow_le_pow_left₀ (by norm_num [U]) hcon 2; exact mul_le_mul_of_nonneg_left this (by norm_num)
    have h2 : b * U ≤ b * uStar := mul_le_mul_of_nonneg_left hcon hb0
    rw [hcx] at hr; linarith

lemma b_pos : 0 < b := Real.sqrt_pos.mpr (by have := Real.exp_pos 1; positivity)

lemma core (p q : ℝ) :
    (1 - uStar / (6 * (b + 2 * a * uStar))) * (2 * p ^ 2 - q ^ 2 / 12) +
      uStar / (6 * (b + 2 * a * uStar)) * ((2 - c) * p ^ 2 + b * (p * q) + 15 / 2 * q ^ 2)
      ≤ (2 - uStar ^ 2 / 12) * p ^ 2 := by
  have hu := uStar_pos
  have hb := b_pos
  have ha : a = 91 / 12 := rfl
  have hD : 0 < b + 2 * a * uStar := by rw [ha]; positivity
  have hr := uStar_root
  have key : (1 - uStar / (6 * (b + 2 * a * uStar))) * (2 * p ^ 2 - q ^ 2 / 12) +
      uStar / (6 * (b + 2 * a * uStar)) * ((2 - c) * p ^ 2 + b * (p * q) + 15 / 2 * q ^ 2)
      - (2 - uStar ^ 2 / 12) * p ^ 2 = - (b / (12 * (b + 2 * a * uStar))) * (q - uStar * p) ^ 2 := by
    field_simp
    rw [ha] at hr ⊢
    linear_combination (24 * uStar * p ^ 2) * hr
  have : 0 ≤ (b / (12 * (b + 2 * a * uStar))) * (q - uStar * p) ^ 2 := by positivity
  linarith

lemma M_le_D {ι : Type*} [Fintype ι] (y d : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) :
    ClientProfile.M y d ≤ ClientProfile.D y d := by
  unfold ClientProfile.M ClientProfile.D
  apply Finset.sum_le_sum
  intro i _
  have h1 : d i - ClientProfile.V y d = ∑ q, y q * (d i - d q) := by
    unfold ClientProfile.V
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy1, one_mul]
  have h2 : |d i - ClientProfile.V y d| ≤ ∑ q, y q * |d i - d q| := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [abs_mul, abs_of_nonneg (hy q)]
  calc y i * |d i - ClientProfile.V y d| ≤ y i * ∑ q, y q * |d i - d q| :=
        mul_le_mul_of_nonneg_left h2 (hy i)
    _ = ∑ q, y i * y q * |d i - d q| := by rw [Finset.mul_sum]; simp [mul_assoc]

lemma V_nonneg {ι : Type*} [Fintype ι] (y d : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ ClientProfile.V y d :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hy i) (hd i))

lemma M_nonneg {ι : Type*} [Fintype ι] (y d : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ ClientProfile.M y d :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hy i) (abs_nonneg _))

end P2MHelper81

open MeasureTheory IterRoundKMedian.Main ClientProfile Combination P2MHelper81 in
theorem solution {C ι Ω : Type*} [Fintype C] [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x dist : C → ι → ℝ) (hx : ∀ j i, 0 ≤ x j i) (hx1 : ∀ j, ∑ i, x j i = 1)
    (hdist : ∀ j i, 0 ≤ dist j i)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (c₁ c₂ : C → Ω → ℝ) (hc₁ : ∀ j ω, 0 ≤ c₁ j ω) (hc₂ : ∀ j ω, 0 ≤ c₂ j ω)
    (hi₁ : ∀ j, Integrable (c₁ j) P) (hi₂ : ∀ j, Integrable (c₂ j) P)
    (h90 : ∀ j, ∫ ω, c₁ j ω ∂P ≤ (1 + ρ) * (2 * V (x j) (dist j) - D (x j) (dist j) / 12))
    (h91 : ∀ j, ∫ ω, c₂ j ω ∂P ≤ (1 + 2 / Real.exp 1) * V (x j) (dist j)
      + Real.sqrt (90 * V (x j) (dist j) * M (x j) (dist j) / Real.exp 1)
      + 15 / 2 * M (x j) (dist j)) :
    ∫ ω, min (∑ j, c₁ j ω) (∑ j, c₂ j ω) ∂P ≤ (1 + ρ) * alphaStar * ∑ j, V (x j) (dist j) ∧
      |betaStar - 0.00188669438974| ≤ 5e-15 ∧ |alphaStar - 1.99984277546752| ≤ 5e-15 := by
  obtain ⟨hL, hU⟩ := uStar_bounds
  have hu := uStar_pos
  have hb := b_pos
  have ha : a = 91 / 12 := rfl
  have hbeta : betaStar = uStar ^ 2 := rfl
  have halpha : alphaStar = 2 - uStar ^ 2 / 12 := rfl
  have hL2 : (0.04343609547074943 : ℝ) ^ 2 < uStar ^ 2 := pow_lt_pow_left₀ hL (by norm_num) two_ne_zero
  have hU2 : uStar ^ 2 < (0.04343609547074944 : ℝ) ^ 2 := pow_lt_pow_left₀ hU hu.le two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [hbeta, abs_le]; constructor <;> norm_num at hL2 hU2 ⊢ <;> linarith
  · rw [halpha, abs_le]; constructor <;> norm_num at hL2 hU2 ⊢ <;> linarith
  set μ := uStar / (6 * (b + 2 * a * uStar)) with hμdef
  have hD : 0 < b + 2 * a * uStar := by rw [ha]; positivity
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμdef, div_le_one (by positivity)]; rw [ha]; nlinarith
  have hlam0 : 0 ≤ 1 - μ := by linarith
  have hS1 : Integrable (fun ω => ∑ j, c₁ j ω) P := integrable_finset_sum _ (fun j _ => hi₁ j)
  have hS2 : Integrable (fun ω => ∑ j, c₂ j ω) P := integrable_finset_sum _ (fun j _ => hi₂ j)
  have step1 : ∫ ω, min (∑ j, c₁ j ω) (∑ j, c₂ j ω) ∂P ≤
      ∫ ω, ((1 - μ) * ∑ j, c₁ j ω + μ * ∑ j, c₂ j ω) ∂P := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun ω => le_min (Finset.sum_nonneg (fun j _ => hc₁ j ω))
        (Finset.sum_nonneg (fun j _ => hc₂ j ω)))
    · exact (hS1.const_mul _).add (hS2.const_mul _)
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      have h1 := min_le_left (∑ j, c₁ j ω) (∑ j, c₂ j ω)
      have h2 := min_le_right (∑ j, c₁ j ω) (∑ j, c₂ j ω)
      have := mul_le_mul_of_nonneg_left h1 hlam0
      have := mul_le_mul_of_nonneg_left h2 hμ0
      show min _ _ ≤ _
      nlinarith
  have step2 : ∫ ω, ((1 - μ) * ∑ j, c₁ j ω + μ * ∑ j, c₂ j ω) ∂P =
      ∑ j, ((1 - μ) * ∫ ω, c₁ j ω ∂P + μ * ∫ ω, c₂ j ω ∂P) := by
    rw [integral_add (hS1.const_mul _) (hS2.const_mul _), integral_const_mul, integral_const_mul,
      integral_finset_sum _ (fun j _ => hi₁ j), integral_finset_sum _ (fun j _ => hi₂ j),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine step1.trans (step2.le.trans (Finset.sum_le_sum (fun j _ => ?_)))
  set Vj := V (x j) (dist j)
  set Mj := M (x j) (dist j)
  set Dj := D (x j) (dist j)
  have hV : 0 ≤ Vj := V_nonneg _ _ (hx j) (hdist j)
  have hM : 0 ≤ Mj := M_nonneg _ _ (hx j)
  have hMD : Mj ≤ Dj := M_le_D _ _ (hx j) (hx1 j)
  have hsq : Real.sqrt (90 * Vj * Mj / Real.exp 1) = b * (Real.sqrt Vj * Real.sqrt Mj) := by
    have : 90 * Vj * Mj / Real.exp 1 = 90 / Real.exp 1 * (Vj * Mj) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul hV]; rfl
  have hc : 2 - c = 1 + 2 / Real.exp 1 := by unfold c; ring
  have hcore := core (Real.sqrt Vj) (Real.sqrt Mj)
  rw [Real.sq_sqrt hV, Real.sq_sqrt hM, hc] at hcore
  have h1 := mul_le_mul_of_nonneg_left (h90 j) hlam0
  have h2 := mul_le_mul_of_nonneg_left (h91 j) hμ0
  rw [hsq] at h2
  have hB : 0 ≤ (1 + 2 / Real.exp 1) * Vj + b * (Real.sqrt Vj * Real.sqrt Mj) + 15 / 2 * Mj := by
    have := Real.exp_pos 1; positivity
  have e1 : (1 - μ) * ((1 + ρ) * (2 * Vj - Dj / 12)) ≤ (1 + ρ) * ((1 - μ) * (2 * Vj - Mj / 12)) := by
    have : (1 - μ) * (1 + ρ) * (Mj - Dj) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  have e2 : μ * ((1 + 2 / Real.exp 1) * Vj + b * (Real.sqrt Vj * Real.sqrt Mj) + 15 / 2 * Mj) ≤
      (1 + ρ) * (μ * ((1 + 2 / Real.exp 1) * Vj + b * (Real.sqrt Vj * Real.sqrt Mj) + 15 / 2 * Mj)) := by
    have : 0 ≤ ρ * (μ * ((1 + 2 / Real.exp 1) * Vj + b * (Real.sqrt Vj * Real.sqrt Mj) + 15 / 2 * Mj)) :=
      by positivity
    nlinarith
  have e3 := mul_le_mul_of_nonneg_left hcore (by linarith : (0:ℝ) ≤ 1 + ρ)
  rw [halpha]
  nlinarith
