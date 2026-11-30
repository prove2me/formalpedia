-- Prove2me | solution 1 for MaoLowDegree.Counterexample.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:49:50.783248+00:00
-- url     : https://prove2.me/submissions/c9447611-de79-4644-92fd-bc3ffb71cb47

import Definitions.hex_ae.hex_16.Def_MaoLowDegree_Counterexample_computationalClaims
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

open Classical Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample.L35

open MaoLowDegree.Counterexample

lemma bE_eq (u : ℝ) : binaryEntropy u = Real.binEntropy u / Real.log 2 := by
  unfold binaryEntropy log₂ Real.binEntropy
  rw [Real.log_inv, Real.log_inv]; ring

lemma bE_cont : Continuous binaryEntropy := by
  have : binaryEntropy = fun u => Real.binEntropy u / Real.log 2 := funext bE_eq
  rw [this]; fun_prop

lemma bE_zero : binaryEntropy 0 = 0 := by simp [bE_eq]

lemma bE_small (b : ℝ) (hb : 0 < b) :
    ∃ x₀ > 0, ∀ x, 0 ≤ x → x ≤ x₀ → b * binaryEntropy x < 1/4 := by
  have hc := bE_cont.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc (1/(4*b)) (by positivity)
  refine ⟨δ/2, by positivity, fun x hx0 hx => ?_⟩
  have h1 := h (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith)
  rw [bE_zero, Real.dist_eq, sub_zero] at h1
  have h2 : binaryEntropy x < 1/(4*b) := lt_of_le_of_lt (le_abs_self _) h1
  calc b * binaryEntropy x < b * (1/(4*b)) := mul_lt_mul_of_pos_left h2 hb
    _ = 1/4 := by field_simp

lemma bE_pow_ge (k : ℕ) : (k : ℝ) * (1/2 : ℝ)^k ≤ binaryEntropy ((1/2 : ℝ)^k) := by
  unfold binaryEntropy log₂
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log ((1/2 : ℝ)^k) = -(k * Real.log 2) := by
    rw [Real.log_pow, one_div, Real.log_inv]; ring
  have hp : 0 < (1/2 : ℝ)^k := by positivity
  have hp1 : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlog : Real.log (1 - (1/2 : ℝ)^k) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  rw [hu]
  have e1 : -(1/2 : ℝ)^k * (-(↑k * Real.log 2) / Real.log 2) = k * (1/2 : ℝ)^k := by
    field_simp
  have e2 : 0 ≤ -(1 - (1/2 : ℝ)^k) * (Real.log (1 - (1/2 : ℝ)^k) / Real.log 2) := by
    have : Real.log (1 - (1/2 : ℝ)^k) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hl2.le
    nlinarith
  linarith

lemma lam_le (a : ℝ) (ha : 0 < a) (ε : Rate)
    (hε : ε.val ≤ 1 - (2 : ℝ) ^ (-(1 / (4 * a)))) : a * noiseExponent ε ≤ 1/4 := by
  unfold noiseExponent log₂
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (2 : ℝ) ^ (-(1 / (4 * a))) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (2 : ℝ) ^ (-(1 / (4 * a))) ≤ 1 - ε.val := by linarith
  have h2 : Real.log ((2 : ℝ) ^ (-(1 / (4 * a)))) ≤ Real.log (1 - ε.val) :=
    Real.log_le_log hpos h1
  rw [Real.log_rpow (by norm_num)] at h2
  have h3 : -(Real.log (1 - ε.val) / Real.log 2) ≤ 1 / (4 * a) := by
    rw [neg_le, le_div_iff₀ hl2]; linarith
  calc a * -(Real.log (1 - ε.val) / Real.log 2) ≤ a * (1 / (4 * a)) :=
        mul_le_mul_of_nonneg_left h3 ha.le
    _ = 1/4 := by field_simp

theorem main (γ₀ : ℝ) (hγ : 0 < γ₀) (r : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ a σ : ℚ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      NullConditions γ₀ a σ ∧ (a : ℝ) * binaryEntropy ((σ : ℝ) / a) < 1 ∧
      ∀ ε : Rate, ε.val ≤ ε₀ → PlantedConditions r b a σ ε := by
  obtain ⟨x₀, hx₀, hsm⟩ := bE_small b hb
  obtain ⟨x₁, hx₁, hsm1⟩ := bE_small 1 one_pos
  set m : ℝ := min x₀ (1/2) with hm
  have hmpos : 0 < m := lt_min hx₀ (by norm_num)
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (lt_min hγ (lt_min hx₁ (by norm_num : (0:ℝ) < 1/2)))
    (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((r : ℝ) / (b * m))
  set k : ℕ := max (max k₁ k₂) 1 with hk
  have hkk₁ : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkk₂ : (k₂ : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
  set u : ℝ := (1/2 : ℝ)^k with hu
  have hupos : 0 < u := by positivity
  have hule : u ≤ (1/2 : ℝ)^k₁ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkk₁
  have huγ : u < γ₀ := lt_of_le_of_lt hule (lt_of_lt_of_le hk₁ (min_le_left _ _))
  have hux₁ : u ≤ x₁ := le_of_lt (lt_of_le_of_lt hule (lt_of_lt_of_le hk₁
    (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hu2 : u < 1/2 := lt_of_le_of_lt hule (lt_of_lt_of_le hk₁
    (le_trans (min_le_right _ _) (min_le_right _ _)))
  set h : ℝ := binaryEntropy u with hh
  have hge : (k : ℝ) * u ≤ h := bE_pow_ge k
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hge
  have hlt : h < 1/4 := by have := hsm1 u hupos.le hux₁; linarith
  have hint : max 2 (1 / (2 * h)) < 1 / h := by
    apply max_lt
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hint
  have ha2' : (2 : ℝ) < a := lt_of_le_of_lt (le_max_left _ _) ha1
  have ha3 : 1 / (2 * h) < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha1
  have hapos : (0 : ℝ) < a := by linarith
  have uq : ((1/2 : ℚ)^k : ℚ) = (u : ℝ) := by rw [hu]; push_cast; ring
  set σ : ℚ := a * (1/2 : ℚ)^k with hσ
  have hσr : (σ : ℝ) = a * u := by rw [hσ]; push_cast; rw [hu]
  have hσa : (σ : ℝ) / a = u := by rw [hσr]; field_simp
  have hau1 : (a : ℝ) * h < 1 := by
    have := (lt_div_iff₀ hpos).mp ha2; linarith
  have hau2 : (1/2 : ℝ) < a * h := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * h)).mp ha3; linarith
  -- a * u < 1 / k
  have hauk : (a : ℝ) * u * k < 1 := by
    have : (a : ℝ) * (k * u) ≤ a * h := mul_le_mul_of_nonneg_left hge hapos.le
    nlinarith
  have hx : (r : ℝ) * σ / b < m := by
    rw [hσr]
    have hk2 : (r : ℝ) / (b * m) < k := lt_of_lt_of_le hk₂ hkk₂
    rw [div_lt_iff₀ (by positivity)] at hk2
    rw [div_lt_iff₀ hb]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hkpos : (0 : ℝ) < k := by linarith
    -- r * (a u) * k < r ≤ ... ; r*(a*u) ≤ r / k < b m
    by_cases hr : (r : ℝ) = 0
    · rw [hr]; simp; positivity
    · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne hr0 (Ne.symm hr)
      have : (r : ℝ) * (a * u) * k < r := by nlinarith
      nlinarith
  have hx0 : (0 : ℝ) ≤ (r : ℝ) * σ / b := by
    rw [hσr]; positivity
  set c : ℝ := 1 / (4 * (a : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  have hrp : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrp0 : 0 < (2 : ℝ) ^ (-c) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨a, σ, 1 - (2 : ℝ) ^ (-c), by linarith, by linarith, ?_, ?_, ?_⟩
  · refine ⟨by exact_mod_cast hapos, ?_, ha2', ?_, ?_⟩
    · have : (0 : ℝ) < σ := by rw [hσr]; positivity
      exact_mod_cast this
    · rw [hσa]; exact lt_min huγ hu2
    · rw [hσa]; exact hau2
  · rw [hσa]; exact hau1
  · intro ε hε
    refine ⟨lt_of_lt_of_le hx (min_le_right _ _), ?_⟩
    have h1 := hsm _ hx0 (le_trans hx.le (min_le_left _ _))
    have h2 := lam_le a hapos ε hε
    linarith

end MaoLowDegree.Counterexample.L35

open MaoLowDegree.Counterexample

theorem solution (γ₀ : ℝ) (hγ : 0 < γ₀) (hpunct : Puncturing γ₀)
    (r : ℕ) (hr : 3 ≤ r) (b : ℝ) (hb : 0 < b) :
    ∃ a σ : ℚ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      NullConditions γ₀ a σ ∧ (a : ℝ) * binaryEntropy ((σ : ℝ) / a) < 1 ∧
      ∀ ε : Rate, ε.val ≤ ε₀ → PlantedConditions r b a σ ε :=
  L35.main γ₀ hγ r b hb
