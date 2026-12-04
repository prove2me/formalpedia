-- Prove2me | solution 1 for EffRobustLearn.eq_A_10
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:04:55.996285+00:00
-- url     : https://prove2.me/submissions/bf2b5341-6502-4318-aa4a-ae50bf612aa2

import Mathlib
import Definitions.hex_25.hex_cf.Def_EffRobustLearn_signPM
import Definitions.hex_5c.hex_ab.Def_EffRobustLearn_majK

open EffRobustLearn

namespace EffRobustLearnAux

theorem sum_prod (k : ℕ) (g : Bool → ℝ) :
    ∑ z : Fin k → Bool, ∏ i, g (z i) = (g true + g false) ^ k := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool)) (fun _ b => g b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

theorem sign_cases (x : ℝ) : signPM x = 1 ∨ signPM x = -1 := by
  unfold signPM
  split_ifs <;> simp

theorem sign_mul (μ : ℝ) : signPM μ * μ = |μ| := by
  unfold signPM
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]
    ring

theorem term_bounds (μ s : ℝ) (hs : s = 1 ∨ s = -1) :
    0 ≤ (signPM μ - s) * μ ∧ (signPM μ - s) * μ ≤ 2 * |μ| := by
  have e : (signPM μ - s) * μ = |μ| - s * μ := by rw [sub_mul, sign_mul]
  rw [e]
  rcases hs with rfl | rfl
  · constructor <;> linarith [le_abs_self μ, neg_abs_le μ]
  · constructor <;> linarith [le_abs_self μ, neg_abs_le μ]

theorem radPmf_nonneg (μ : ℝ) (h1 : -1 ≤ μ) (h2 : μ ≤ 1) (b : Bool) : 0 ≤ radPmf μ b := by
  unfold radPmf pm
  cases b <;> simp <;> linarith

theorem P_sum (k : ℕ) (μ : ℝ) : ∑ z : Fin k → Bool, ∏ i, radPmf μ (z i) = 1 := by
  rw [sum_prod]
  have : radPmf μ true + radPmf μ false = 1 := by
    simp [radPmf, pm]
    ring
  rw [this, one_pow]

theorem T_eq (k : ℕ) (μ : ℝ) :
    (signPM μ - majK k μ) * μ =
      ∑ z : Fin k → Bool, (∏ i, radPmf μ (z i)) *
        ((signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ) := by
  have e : ∀ z : Fin k → Bool, (∏ i, radPmf μ (z i)) *
        ((signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ) =
      (∏ i, radPmf μ (z i)) * (signPM μ * μ) -
        (∏ i, radPmf μ (z i)) * signPM ((1 / (k : ℝ)) * ∑ i, pm (z i)) * μ := fun z => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, P_sum]
  unfold majK
  ring

theorem ratio (k : ℕ) (hk : 1 ≤ k) (μ : ℝ) (h1 : -1 < μ) (h2 : μ < 1) (z : Fin k → Bool)
    (hs : signPM μ ≠ signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) :
    (1 - μ ^ 2) ^ k ≤ (∏ i, (1 - μ * pm (z i))) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 < 1 - μ := by linarith
  have hb : 0 < 1 + μ := by linarith
  have hr : 0 < (1 + μ) / (1 - μ) := div_pos hb ha
  have hterm : ∀ b : Bool,
      (1 - μ * pm b) ^ 2 = (1 - μ ^ 2) * ((1 + μ) / (1 - μ)) ^ (-(pm b)) := by
    intro b
    cases b
    · simp only [pm, Bool.false_eq_true, if_false, neg_neg, Real.rpow_one]
      field_simp
      ring
    · simp only [pm, if_true, Real.rpow_neg_one]
      field_simp
      ring
  have hW : (∏ i, (1 - μ * pm (z i))) ^ 2 =
      (1 - μ ^ 2) ^ k * ((1 + μ) / (1 - μ)) ^ (∑ i, -(pm (z i))) := by
    rw [← Finset.prod_pow, Real.rpow_sum_of_pos hr]
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hW]
  have hx : 0 ≤ (1 - μ ^ 2) ^ k := pow_nonneg (by nlinarith) k
  refine le_mul_of_one_le_right hx ?_
  rw [Finset.sum_neg_distrib]
  by_cases hμ : 0 ≤ μ
  · have hS : (1 / (k : ℝ)) * ∑ i, pm (z i) < 0 := by
      by_contra hc
      apply hs
      unfold signPM
      rw [if_pos hμ, if_pos (not_lt.mp hc)]
    have hS' : ∑ i, pm (z i) < 0 := by
      by_contra hc
      exact absurd hS (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp hc)))
    exact Real.one_le_rpow ((one_le_div ha).mpr (by linarith)) (by linarith)
  · have hS : 0 ≤ (1 / (k : ℝ)) * ∑ i, pm (z i) := by
      by_contra hc
      apply hs
      unfold signPM
      rw [if_neg hμ, if_neg hc]
    have hS' : 0 ≤ ∑ i, pm (z i) := by
      by_contra hc
      exact absurd hS (not_le.mpr (mul_neg_of_pos_of_neg (by positivity) (not_le.mp hc)))
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr
      ((div_le_one ha).mpr (by linarith [not_le.mp hμ])) (by linarith)

theorem xpow (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    x * (1 - x) ^ k ≤ 1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have hp : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  have hprod : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · nlinarith
    · nlinarith
  have h3 : (1 - x) ^ k * (1 + (k : ℝ) * x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hb hp) hprod
  rw [le_div_iff₀ hk']
  nlinarith

theorem interior (k : ℕ) (hk : 1 ≤ k) (μ : ℝ) (h1 : -1 < μ) (h2 : μ < 1) :
    (signPM μ - majK k μ) * μ ≤ 2 / Real.sqrt k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < 1 - μ ^ 2 := by nlinarith
  have hxk : 0 < (1 - μ ^ 2) ^ k := pow_pos hx k
  set q : ℝ := Real.sqrt ((1 - μ ^ 2) ^ k) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hxk
  have hq2 : q * q = (1 - μ ^ 2) ^ k := Real.mul_self_sqrt hxk.le
  have hW0 : ∀ z : Fin k → Bool, 0 ≤ ∏ i, (1 - μ * pm (z i)) := fun z =>
    Finset.prod_nonneg fun i _ => by
      unfold pm
      split_ifs <;> linarith
  have hP0 : ∀ z : Fin k → Bool, 0 ≤ ∏ i, radPmf μ (z i) := fun z =>
    Finset.prod_nonneg fun i _ => radPmf_nonneg μ h1.le h2.le _
  have hterm : ∀ z : Fin k → Bool,
      (signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ * q ≤
        2 * |μ| * ∏ i, (1 - μ * pm (z i)) := by
    intro z
    rcases eq_or_ne (signPM μ) (signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) with h | h
    · rw [h, sub_self, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (hW0 z)
    · have hD := ratio k hk μ h1 h2 z h
      have hqW : q ≤ ∏ i, (1 - μ * pm (z i)) := by
        rw [← Real.sqrt_sq (hW0 z)]
        exact Real.sqrt_le_sqrt hD
      calc (signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ * q
          ≤ 2 * |μ| * q :=
            mul_le_mul_of_nonneg_right (term_bounds μ _ (sign_cases _)).2 hq0.le
        _ ≤ 2 * |μ| * ∏ i, (1 - μ * pm (z i)) :=
            mul_le_mul_of_nonneg_left hqW (by positivity)
  have hE : ∑ z : Fin k → Bool, (∏ i, radPmf μ (z i)) * ∏ i, (1 - μ * pm (z i)) =
      (1 - μ ^ 2) ^ k := by
    have e : ∀ z : Fin k → Bool, (∏ i, radPmf μ (z i)) * ∏ i, (1 - μ * pm (z i)) =
        ∏ i, (radPmf μ (z i) * (1 - μ * pm (z i))) := fun z => Finset.prod_mul_distrib.symm
    simp only [e]
    rw [sum_prod (g := fun b => radPmf μ b * (1 - μ * pm b))]
    congr 1
    simp [radPmf, pm]
    ring
  have hTq : (signPM μ - majK k μ) * μ * q ≤ 2 * |μ| * q * q := by
    rw [T_eq, Finset.sum_mul, mul_assoc (2 * |μ|), hq2, ← hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc (∏ i, radPmf μ (z i)) *
          ((signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ) * q
        = (∏ i, radPmf μ (z i)) *
          ((signPM μ - signPM ((1 / (k : ℝ)) * ∑ i, pm (z i))) * μ * q) := by ring
      _ ≤ (∏ i, radPmf μ (z i)) * (2 * |μ| * ∏ i, (1 - μ * pm (z i))) :=
          mul_le_mul_of_nonneg_left (hterm z) (hP0 z)
      _ = 2 * |μ| * ((∏ i, radPmf μ (z i)) * ∏ i, (1 - μ * pm (z i))) := by ring
  have hT2 : (signPM μ - majK k μ) * μ ≤ 2 * |μ| * q := le_of_mul_le_mul_right hTq hq0
  have hμq : |μ| * q ≤ (Real.sqrt k)⁻¹ := by
    have hsq : (|μ| * q) ^ 2 ≤ (k : ℝ)⁻¹ := by
      have := xpow k hk (μ ^ 2) (sq_nonneg μ) (by nlinarith)
      rw [mul_pow, sq_abs, sq q, hq2]
      rwa [one_div] at this
    have := Real.abs_le_sqrt hsq
    rw [Real.sqrt_inv] at this
    exact le_trans (le_abs_self _) this
  calc (signPM μ - majK k μ) * μ ≤ 2 * (|μ| * q) := by linarith
    _ ≤ 2 * (Real.sqrt k)⁻¹ := by linarith
    _ = 2 / Real.sqrt k := by rw [div_eq_mul_inv]

theorem boundary_pos (k : ℕ) (hk : 1 ≤ k) : (signPM 1 - majK k 1) * 1 = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [T_eq]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : ∀ i, z i = true
  · have e : (1 / (k : ℝ)) * ∑ i, pm (z i) = 1 := by
      simp [h, pm]
      field_simp
    rw [e, sub_self, zero_mul, mul_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : z i = false := by simpa using hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [radPmf, pm, hz]), zero_mul]

theorem boundary_neg (k : ℕ) (hk : 1 ≤ k) : (signPM (-1) - majK k (-1)) * (-1) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [T_eq]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : ∀ i, z i = false
  · have e : (1 / (k : ℝ)) * ∑ i, pm (z i) = -1 := by
      simp [h, pm]
      field_simp
    rw [e, sub_self, zero_mul, mul_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : z i = true := by simpa using hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [radPmf, pm, hz]), zero_mul]

end EffRobustLearnAux

theorem solution (k : ℕ) (hk : 1 ≤ k) (μ : ℝ) (h1 : -1 ≤ μ) (h2 : μ ≤ 1) :
    0 ≤ (signPM μ - majK k μ) * μ ∧ (signPM μ - majK k μ) * μ ≤ 2 / Real.sqrt k := by
  constructor
  · rw [EffRobustLearnAux.T_eq]
    refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun i _ => EffRobustLearnAux.radPmf_nonneg μ h1 h2 _
    · exact (EffRobustLearnAux.term_bounds μ _ (EffRobustLearnAux.sign_cases _)).1
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, EffRobustLearnAux.boundary_neg k hk]
      positivity
    · rcases eq_or_lt_of_le h2 with h' | h'
      · rw [h', EffRobustLearnAux.boundary_pos k hk]
        positivity
      · exact EffRobustLearnAux.interior k hk μ h h'
