-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_identric_mean_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:14:59.471062+00:00
-- url     : https://prove2.me/submissions/3e3bbdb0-5322-4226-932b-fd12b91cd768

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_6c.hex_aa.Thm_PriorAgnosticAgg_RegGen_negquad_arith_sandwich

universe u

namespace PriorAgnosticAgg
namespace Identric

open Real

/-- `2u ≤ log(1+u) − log(1−u) ≤ 2u − u·log(1−u²)` for `0 ≤ u < 1` -/
lemma artanh_two {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    2 * u ≤ log (1 + u) - log (1 - u) ∧ log (1 + u) - log (1 - u) - 2 * u ≤ -u * log (1 - u ^ 2) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hterm : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * u ^ (2 * k + 1) := fun k => by positivity
  constructor
  · have := le_hasSum hs 0 (fun k _ => hterm k)
    simpa using this
  · have hs1 := (hasSum_nat_add_iff' 1).2 hs
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add, pow_one,
      div_one, mul_one] at hs1
    have hu2 : |u ^ 2| < 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have hl := (Real.hasSum_pow_div_log_of_abs_lt_one hu2).mul_left u
    have hle : ∀ n : ℕ, (2 : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) * u ^ (2 * (n + 1) + 1)
        ≤ u * ((u ^ 2) ^ (n + 1) / (n + 1)) := by
      intro n
      have e : u * ((u ^ 2) ^ (n + 1) / (n + 1)) = (1 / ((n:ℝ) + 1)) * u ^ (2 * (n + 1) + 1) := by
        rw [← pow_mul]; ring
      rw [e]
      have hp : 0 ≤ u ^ (2 * (n + 1) + 1) := by positivity
      have hk : (2 : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ≤ 1 / ((n:ℝ) + 1) := by
        push_cast
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right hk hp
    have := hasSum_le hle hs1 hl
    linarith

/-- the identric mean (value `a` on the diagonal) -/
noncomputable def idm (a b : ℝ) : ℝ :=
  if a = b then a else exp ((b * log b - a * log a) / (b - a) - 1)

lemma idm_symm (a b : ℝ) : idm a b = idm b a := by
  unfold idm
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 2
    rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm h)) (sub_ne_zero.2 h)]; ring

/-- for `0 < a < b`: `log √(ab) ≤ (b log b − a log a)/(b − a) − 1 ≤ log((a+b)/2)` -/
lemma log_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (log a + log b) / 2 ≤ (b * log b - a * log a) / (b - a) - 1 ∧
      (b * log b - a * log a) / (b - a) - 1 ≤ log ((a + b) / 2) := by
  have hb : 0 < b := ha.trans hab
  set m := (a + b) / 2 with hm
  have m0 : 0 < m := by rw [hm]; positivity
  set u := (b - a) / (a + b) with hu
  have hab' : 0 < a + b := by linarith
  have u0 : 0 < u := div_pos (by linarith) hab'
  have u1 : u < 1 := by rw [hu, div_lt_one hab']; linarith
  have eb : b = m * (1 + u) := by rw [hm, hu]; field_simp; ring
  have ea : a = m * (1 - u) := by rw [hm, hu]; field_simp; ring
  have p1 : 0 < 1 + u := by linarith
  have p2 : 0 < 1 - u := by linarith
  have lb : log b = log m + log (1 + u) := by rw [eb, log_mul m0.ne' p1.ne']
  have la : log a = log m + log (1 - u) := by rw [ea, log_mul m0.ne' p2.ne']
  have l2 : log (1 - u ^ 2) = log (1 + u) + log (1 - u) := by
    rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, log_mul p1.ne' p2.ne']
  have key : (b * log b - a * log a) / (b - a) - 1 =
      log m + (log (1 + u) - log (1 - u) + u * log (1 - u ^ 2) - 2 * u) / (2 * u) := by
    have u0' : u ≠ 0 := u0.ne'
    have hba : b - a = 2 * m * u := by rw [eb, ea]; ring
    rw [hba, lb, la, l2, eb, ea]
    field_simp
    ring
  obtain ⟨h1, h2⟩ := artanh_two u0.le u1
  rw [key]
  constructor
  · have e2 : (log (1 + u) - log (1 - u) + u * log (1 - u ^ 2) - 2 * u) / (2 * u) =
        log (1 - u ^ 2) / 2 + (log (1 + u) - log (1 - u) - 2 * u) / (2 * u) := by
      field_simp; ring
    have hnn : 0 ≤ (log (1 + u) - log (1 - u) - 2 * u) / (2 * u) :=
      div_nonneg (by linarith) (by positivity)
    rw [e2, la, lb, l2]
    linarith
  · have : (log (1 + u) - log (1 - u) + u * log (1 - u ^ 2) - 2 * u) / (2 * u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith

lemma bounds_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.sqrt (a * b) ≤ idm a b ∧ idm a b ≤ (a + b) / 2 := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨l, r⟩ := log_bounds ha hab
  have hv : idm a b = exp ((b * log b - a * log a) / (b - a) - 1) := by
    unfold idm; rw [if_neg hab.ne]
  rw [hv]
  constructor
  · have hs : Real.sqrt (a * b) = exp ((log a + log b) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha hb), log_mul ha.ne' hb.ne']
      congr 1; ring
    rw [hs]; exact exp_le_exp.2 l
  · calc exp ((b * log b - a * log a) / (b - a) - 1) ≤ exp (log ((a + b) / 2)) := exp_le_exp.2 r
      _ = (a + b) / 2 := exp_log (by positivity)

lemma bounds_zero {b : ℝ} (hb : 0 < b) : 0 ≤ idm 0 b ∧ idm 0 b ≤ (0 + b) / 2 := by
  have hv : idm 0 b = b / exp 1 := by
    unfold idm; rw [if_neg hb.ne]
    simp only [zero_mul, sub_zero]
    rw [mul_div_cancel_left₀ _ hb.ne', exp_sub, exp_log hb]
  rw [hv]
  have he : 2 ≤ exp 1 := by have := add_one_le_exp (1:ℝ); linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma env_le_geo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ Real.sqrt (a * b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  rcases eq_or_lt_of_le hb with h' | h'
  · subst h'; simp
  have hab : 0 < a * b := mul_pos h h'
  have hs : Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ 1 / Real.sqrt (a * b) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hab.le,
      div_le_div_iff₀ (by positivity) hab]
    nlinarith [sq_nonneg (a - b)]
  calc a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ a * b * (1 / Real.sqrt (a * b)) :=
        mul_le_mul_of_nonneg_left hs hab.le
    _ = Real.sqrt (a * b) := by
        have hq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 hab
        field_simp
        rw [Real.sq_sqrt hab.le]

lemma sand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ idm a b ∧ idm a b ≤ (a + b) / 2 := by
  have key : ∀ a b : ℝ, 0 ≤ a → a < b →
      a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ idm a b ∧ idm a b ≤ (a + b) / 2 := by
    intro a b ha hab
    rcases eq_or_lt_of_le ha with h0 | h0
    · subst h0
      obtain ⟨l, r⟩ := bounds_zero hab
      exact ⟨by simpa using l, r⟩
    · obtain ⟨l, r⟩ := bounds_lt h0 hab
      exact ⟨(env_le_geo ha (ha.trans hab.le)).trans l, r⟩
  rcases lt_trichotomy a b with h | h | h
  · exact key a b ha h
  · subst h
    have e : idm a a = a := by unfold idm; simp
    rw [e]
    refine ⟨?_, by linarith⟩
    have := env_le_geo ha ha
    rwa [Real.sqrt_mul_self ha] at this
  · obtain ⟨l, r⟩ := key b a hb h
    rw [idm_symm]
    refine ⟨?_, by linarith⟩
    have e : a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) = b * a * Real.sqrt (2 / (b ^ 2 + a ^ 2)) := by
      rw [mul_comm a b, add_comm (a ^ 2)]
    rw [e]; exact l

lemma measurable_idm : Measurable (Function.uncurry idm) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_diagonal
  have hq : Measurable fun z : ℝ × ℝ => exp ((z.2 * log z.2 - z.1 * log z.1) / (z.2 - z.1) - 1) := by
    fun_prop
  have : Function.uncurry idm = fun z : ℝ × ℝ =>
      if z.1 = z.2 then z.1 else exp ((z.2 * log z.2 - z.1 * log z.1) / (z.2 - z.1) - 1) := by
    funext z; rfl
  rw [this]
  exact Measurable.ite h1 measurable_fst hq

end Identric

/-- **The identric mean is general-minimax.** -/
theorem RegGen_identric_mean_eq_aux :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        Real.exp ((x₂ * Real.log x₂ - x₁ * Real.log x₁) / (x₂ - x₁) - 1))
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_negquad_arith_sandwich (fun x₁ x₂ => Identric.idm x₁ x₂) Identric.measurable_idm
    (fun _ ha _ hb => Identric.sand ha.1 hb.1)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        Real.exp ((x₂ * Real.log x₂ - x₁ * Real.log x₁) / (x₂ - x₁) - 1))
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_identric_mean_eq_aux.{u}
