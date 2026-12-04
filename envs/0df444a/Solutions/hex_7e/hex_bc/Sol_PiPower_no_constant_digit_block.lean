-- Prove2me | solution 1 for PiPower.no_constant_digit_block
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:41.176952+00:00
-- url     : https://prove2.me/submissions/c099dc8a-4785-4916-94a4-c00114147a16

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower
namespace DigitProofs
private theorem run_identity {x : ℝ} {b n : ℕ} {d : ℤ} (l : ℕ)
    (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ((b : ℤ)-1)*⌊(b : ℝ)^(n+l)*x⌋ + d =
      (b : ℤ)^l * (((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := hr l (Nat.lt_succ_self l)
    unfold fractionalDigit at h
    have hi := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Nat.add_succ]
    linear_combination ((b : ℤ)-1)*h + (b : ℤ)*hi

theorem fractionalDigit_bounds (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ fractionalDigit x b n ∧ fractionalDigit x b n < b := by
  unfold fractionalDigit
  have h1 := Int.floor_le ((b : ℝ)^n*x)
  have h2 := Int.lt_floor_add_one ((b : ℝ)^n*x)
  have hb' : (0:ℝ) < b := by positivity
  constructor
  · apply Int.sub_nonneg_of_le
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hb'.le
  · apply sub_lt_iff_lt_add.mpr
    apply Int.floor_lt.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    nlinarith [mul_lt_mul_of_pos_left h2 hb']

/-- Repeating a digit forever after position n approximates any matching run. -/
theorem run_approximation {x : ℝ} {b : ℕ} (hb : 2 ≤ b) {n l : ℕ} (hl : 0 < l)
    {d : ℤ} (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ∃ p : ℤ, |x - (p : ℝ) / (((b : ℝ)-1)*(b : ℝ)^n)| ≤ 1/(b : ℝ)^(n+l) := by
  let p := ((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d
  refine ⟨p, ?_⟩
  have hid : ((b : ℝ)-1)*(⌊(b : ℝ)^(n+l)*x⌋ : ℝ) + d = (b : ℝ)^l*p := by
    dsimp [p]
    exact_mod_cast run_identity l hr
  have hd := fractionalDigit_bounds x hb n
  have hd0 : fractionalDigit x b n = d := by simpa using hr 0 hl
  rw [hd0] at hd
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd.1
  have hd'' : (d:ℝ) ≤ (b:ℝ)-1 := by exact_mod_cast (show d ≤ (b:ℤ)-1 by omega)
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h1 := Int.floor_le ((b:ℝ)^(n+l)*x)
  have h2 := Int.lt_floor_add_one ((b:ℝ)^(n+l)*x)
  have hp : (p:ℝ) / (((b:ℝ)-1)*(b:ℝ)^n) * (b:ℝ)^(n+l) =
      (⌊(b:ℝ)^(n+l)*x⌋ : ℝ) + d / ((b:ℝ)-1) := by
    nth_rw 1 [pow_add]
    field_simp [ne_of_gt (sub_pos.mpr hb'), ne_of_gt (lt_trans zero_lt_one hb')]
    linear_combination -hid
  have hfrac := div_le_one_of_le₀ hd'' (by positivity : 0 ≤ (b:ℝ)-1)
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (b:ℝ)^(n+l) by positivity),
    ← abs_mul, sub_mul, hp, abs_le]
  constructor <;> linarith [div_nonneg hd' (sub_pos.mpr hb').le]

private theorem run_end_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {v : ℝ} (hv : 1 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 0 < l →
      (∀ j < l, fractionalDigit x b (n+j) = fractionalDigit x b n) →
      ((n+l : ℕ) : ℝ) < v*n := by
  filter_upwards [hx v hv] with n hn
  intro l hl hrun
  obtain ⟨p, hp⟩ := run_approximation hb hl hrun
  have hh := (hn p).trans_le hp
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity : (0:ℝ) ≤ b)] at hh
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have := (Real.rpow_lt_rpow_left_iff hb').mp hh
  linarith
end DigitProofs
open DigitProofs
theorem solution {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j < ⌊(1+ε)*n⌋₊ - n,
      fractionalDigit x b (n+j) = fractionalDigit x b n := by
  filter_upwards [run_end_bound hb hx (show 1 < 1+ε/2 by linarith),
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2/ε : ℝ))] with n hn hsize
  intro heq
  have hprod := (div_lt_iff₀ hε).mp hsize
  have hfloor := Nat.lt_floor_add_one ((1+ε)*(n:ℝ))
  have hlt : n < ⌊(1+ε)*(n:ℝ)⌋₊ := by exact_mod_cast (show (n:ℝ) < (⌊(1+ε)*(n:ℝ)⌋₊ : ℝ) by nlinarith)
  have hh := hn _ (Nat.sub_pos_of_lt hlt) heq
  rw [Nat.add_sub_of_le hlt.le] at hh
  nlinarith
