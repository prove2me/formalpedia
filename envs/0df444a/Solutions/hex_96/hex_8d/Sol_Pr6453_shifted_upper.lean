-- Prove2me | solution 1 for Pr6453.shifted_upper
-- status  : ACCEPTED   (prove)
-- author  : @gustasmickus
-- created : 2026-11-08T17:45:03.773951+00:00
-- url     : https://prove2.me/submissions/e981afff-40e8-4702-bccd-4e112c8c46da

/-
PR #6453: the shifted moments — the three tail ratios `α`, `γ`, `δ`.

`α`, `γ` and `δ` are ratios of the two rank moments at the exponents `1-t` and `1-t+1/7`
(`t = 3287019/10⁹`, the tested saving).  Each power is written `r^(1+c) = r · exp (c log r)` with
`|c log r| ≤ 0.7`, so the same exponential enclosure as in `Pr6453.Moment` applies, reusing the
logarithm bounds proved there.
-/
import Definitions.hex_13.hex_d6.Def_Pr6453_RankMoments
import Definitions.hex_2f.hex_9f.Def_Pr6453_Strictification
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 100000

namespace Pr6453

noncomputable section

open Finset

theorem log_2_bounds : (0.693147180300 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.693147180800 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have e : Real.log (2:ℝ) = 1 * Real.log 2 := by
    rw [show (2:ℝ) = 2^1 by norm_num, Real.log_pow]; norm_num
  rw [e]
  constructor <;> linarith

/-- `log 3` to eleven decimal places. -/
theorem log_3_bounds : (1.098612288143 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.098612289154 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/4 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (3:ℝ) = Real.log (3/4) + 2 * Real.log 2 := by
    have h1 : Real.log ((3:ℝ)/4) = Real.log 3 - Real.log 4 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 4 = 2 log 2`. -/
theorem log_4_bounds : (1.386294360600 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (1.386294361600 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have e : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [e]
  constructor <;> linarith

/-- `log 5` to eleven decimal places. -/
theorem log_5_bounds : (1.609437911909 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.609437912919 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1/4 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (5:ℝ) = Real.log (5/4) + 2 * Real.log 2 := by
    have h1 : Real.log ((5:ℝ)/4) = Real.log 5 - Real.log 4 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 6` to eleven decimal places. -/
theorem log_6_bounds : (1.791759468443 : ℝ) ≤ Real.log 6 ∧ Real.log 6 ≤ (1.791759469954 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/4 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (6:ℝ) = Real.log (6/8) + 3 * Real.log 2 := by
    have h1 : Real.log ((6:ℝ)/8) = Real.log 6 - Real.log 8 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (8:ℝ) = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 7` to eleven decimal places. -/
theorem log_7_bounds : (1.945910148275 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.945910149776 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/8 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (7:ℝ) = Real.log (7/8) + 3 * Real.log 2 := by
    have h1 : Real.log ((7:ℝ)/8) = Real.log 7 - Real.log 8 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (8:ℝ) = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 8 = 3 log 2`. -/
theorem log_8_bounds : (2.079441540900 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ (2.079441542400 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have e : Real.log (8:ℝ) = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  rw [e]
  constructor <;> linarith

/-- `log 9` to eleven decimal places. -/
theorem log_9_bounds : (2.197224576556 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ (2.197224578057 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1/8 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (9:ℝ) = Real.log (9/8) + 3 * Real.log 2 := by
    have h1 : Real.log ((9:ℝ)/8) = Real.log 9 - Real.log 8 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (8:ℝ) = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 16 = 4 log 2`. -/
theorem log_16_bounds : (2.772588721200 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ (2.772588723200 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have e : Real.log (16:ℝ) = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  rw [e]
  constructor <;> linarith

/-- `log 17` to eleven decimal places. -/
theorem log_17_bounds : (2.833213343016 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ (2.833213345017 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1/16 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (17:ℝ) = Real.log (17/16) + 4 * Real.log 2 := by
    have h1 : Real.log ((17:ℝ)/16) = Real.log 17 - Real.log 16 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (16:ℝ) = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 24` to eleven decimal places. -/
theorem log_24_bounds : (3.178053829043 : ℝ) ≤ Real.log 24 ∧ Real.log 24 ≤ (3.178053831554 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/4 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (24:ℝ) = Real.log (24/32) + 5 * Real.log 2 := by
    have h1 : Real.log ((24:ℝ)/32) = Real.log 24 - Real.log 32 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (32:ℝ) = 5 * Real.log 2 := by
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 25` to eleven decimal places. -/
theorem log_25_bounds : (3.218875823568 : ℝ) ≤ Real.log 25 ∧ Real.log 25 ≤ (3.218875826069 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/32 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (25:ℝ) = Real.log (25/32) + 5 * Real.log 2 := by
    have h1 : Real.log ((25:ℝ)/32) = Real.log 25 - Real.log 32 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (32:ℝ) = 5 * Real.log 2 := by
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 32 = 5 log 2`. -/
theorem log_32_bounds : (3.465735901500 : ℝ) ≤ Real.log 32 ∧ Real.log 32 ≤ (3.465735904000 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have e : Real.log (32:ℝ) = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
  rw [e]
  constructor <;> linarith

/-- `log 33` to eleven decimal places. -/
theorem log_33_bounds : (3.496507560166 : ℝ) ≤ Real.log 33 ∧ Real.log 33 ≤ (3.496507562667 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1/32 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (33:ℝ) = Real.log (33/32) + 5 * Real.log 2 := by
    have h1 : Real.log ((33:ℝ)/32) = Real.log 33 - Real.log 32 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (32:ℝ) = 5 * Real.log 2 := by
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 56` to eleven decimal places. -/
theorem log_56_bounds : (4.025351689175 : ℝ) ≤ Real.log 56 ∧ Real.log 56 ≤ (4.025351692176 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/8 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (56:ℝ) = Real.log (56/64) + 6 * Real.log 2 := by
    have h1 : Real.log ((56:ℝ)/64) = Real.log 56 - Real.log 64 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (64:ℝ) = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 57` to eleven decimal places. -/
theorem log_57_bounds : (4.043051266274 : ℝ) ≤ Real.log 57 ∧ Real.log 57 ≤ (4.043051269275 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (7/64 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (57:ℝ) = Real.log (57/64) + 6 * Real.log 2 := by
    have h1 : Real.log ((57:ℝ)/64) = Real.log 57 - Real.log 64 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (64:ℝ) = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 73` to eleven decimal places. -/
theorem log_73_bounds : (4.290459439588 : ℝ) ≤ Real.log 73 ∧ Real.log 73 ≤ (4.290459442589 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-9/64 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (73:ℝ) = Real.log (73/64) + 6 * Real.log 2 := by
    have h1 : Real.log ((73:ℝ)/64) = Real.log 73 - Real.log 64 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (64:ℝ) = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `log 145` to eleven decimal places. -/
theorem log_145_bounds : (4.976733740600 : ℝ) ≤ Real.log 145 ∧ Real.log 145 ≤ (4.976733744101 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-17/128 : ℝ)) (by norm_num) 18
  norm_num at h
  have hle := abs_le.mp h
  have e : Real.log (145:ℝ) = Real.log (145/128) + 7 * Real.log 2 := by
    have h1 : Real.log ((145:ℝ)/128) = Real.log 145 - Real.log 128 :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log (128:ℝ) = 7 * Real.log 2 := by
      rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [e]
  constructor <;> linarith [hle.1, hle.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- `x^(1-c) = x * exp (-(c log x))`: the shape every power bound is taken in. -/
theorem rpow_one_sub_eq (x : ℝ) (hx : 0 < x) (c : ℝ) :
    x ^ (1 - c) = x * Real.exp (-(c * Real.log x)) := by
  rw [Real.rpow_def_of_pos hx]
  rw [show Real.log x * (1 - c) = Real.log x + -(c * Real.log x) by ring]
  rw [Real.exp_add, Real.exp_log hx]



/-- `x^c = x · exp ((c-1) log x)` — the shape every shifted power is taken in. -/
theorem rpow_eq_mul_exp (x : ℝ) (hx : 0 < x) (c : ℝ) :
    x ^ c = x * Real.exp ((c - 1) * Real.log x) := by
  rw [Real.rpow_def_of_pos hx]
  rw [show Real.log x * c = Real.log x + (c - 1) * Real.log x by ring]
  rw [Real.exp_add, Real.exp_log hx]

/-- `log 12 = 2 log 2 + log 3`. -/
theorem log_12_bounds : (2.484906648 : ℝ) ≤ Real.log 12 ∧ Real.log 12 ≤ (2.484906652 : ℝ) := by
  obtain ⟨h3, h3'⟩ := log_3_bounds
  have e : Real.log (12:ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, h3, h3']

theorem loT0_1 : (0.999999999000 : ℝ) ≤ (1:ℝ)^(1 - (tested:ℝ)) := by
  rw [Real.one_rpow]; norm_num

theorem hiP0_6 : (6:ℝ)^(1 - (tested:ℝ)) ≤ (5.964766572000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_6_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (6:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (1.791759468443 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (1.791759468443 : ℝ))) ^ m / (m.factorial : ℝ)) = ((3639302911019873913121920223420240871718832739341637668500675834122114447204738803771389013575017286490813766251411247786412557375857770740338669847657440976383525001488632664897596064788680405918266967414126918388779103689299189553047385274204690093984511606303647069432469186763 : ℝ) / 3660800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (1.791759468443 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (1.791759468443 : ℝ)) ≤ ((3639302911019873913121920223420240871718832739341637668500675834122114447204738803771389013575017286490813766251411247786412557375857770740338669847657440976383525001488632664897596064788680405918266967414126918388779103689299189553047385274204690093984511606303647069432469186763 : ℝ) / 3660800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 6) ≤ Real.exp (-(tested:ℝ) * (1.791759468443 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (6:ℝ) * (((3639302911019873913121920223420240871718832739341637668500675834122114447204738803771389013575017286490813766251411247786412557375857770740338669847657440976383525001488632664897596064788680405918266967414126918388779103689299189553047385274204690093984511606303647069432469186763 : ℝ) / 3660800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (5.964766572000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_7 : (7:ℝ)^(1 - (tested:ℝ)) ≤ (6.955369182000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_7_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (7:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (1.945910148275 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (1.945910148275 : ℝ))) ^ m / (m.factorial : ℝ)) = ((17087403571153507870953753612521197663271670642219411140838979259804276108851832166121129558390440942050900937112543895543338074981561879070872193319454545631185741284010498096469812753354836387814023590515910244676443290032191597868802498304393573543613164761917 : ℝ) / 17197049053184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (1.945910148275 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (1.945910148275 : ℝ)) ≤ ((17087403571153507870953753612521197663271670642219411140838979259804276108851832166121129558390440942050900937112543895543338074981561879070872193319454545631185741284010498096469812753354836387814023590515910244676443290032191597868802498304393573543613164761917 : ℝ) / 17197049053184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 7) ≤ Real.exp (-(tested:ℝ) * (1.945910148275 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (7:ℝ) * (((17087403571153507870953753612521197663271670642219411140838979259804276108851832166121129558390440942050900937112543895543338074981561879070872193319454545631185741284010498096469812753354836387814023590515910244676443290032191597868802498304393573543613164761917 : ℝ) / 17197049053184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (6.955369182000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_8 : (8:ℝ)^(1 - (tested:ℝ)) ≤ (7.945505142000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_8_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (8:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (2.079441540900 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (2.079441540900 : ℝ))) ^ m / (m.factorial : ℝ)) = ((254510420707626396936953919605187749914201393279759643526266172012629587849240353973471871704889321545654863911904783486456487807463051291996033941014958386699469786751730531965859035288042984112832404443777660910640662307633876473877541792269452512846423 : ℝ) / 256256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (2.079441540900 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (2.079441540900 : ℝ)) ≤ ((254510420707626396936953919605187749914201393279759643526266172012629587849240353973471871704889321545654863911904783486456487807463051291996033941014958386699469786751730531965859035288042984112832404443777660910640662307633876473877541792269452512846423 : ℝ) / 256256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 8) ≤ Real.exp (-(tested:ℝ) * (2.079441540900 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (8:ℝ) * (((254510420707626396936953919605187749914201393279759643526266172012629587849240353973471871704889321545654863911904783486456487807463051291996033941014958386699469786751730531965859035288042984112832404443777660910640662307633876473877541792269452512846423 : ℝ) / 256256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (7.945505142000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_16 : (16:ℝ)^(1 - (tested:ℝ)) ≤ (15.854845612000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_16_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (16:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (2.772588721200 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (2.772588721200 : ℝ))) ^ m / (m.factorial : ℝ)) = ((3783869852401817061324115848271216078227242334216968157938927047363003402192514733403620889895906833657333916545661888543144231178797981922834543852379896110273558348194221929476508117983653876490316209398025549751226484846497691363960936566462701 : ℝ) / 3818511962890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (2.772588721200 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (2.772588721200 : ℝ)) ≤ ((3783869852401817061324115848271216078227242334216968157938927047363003402192514733403620889895906833657333916545661888543144231178797981922834543852379896110273558348194221929476508117983653876490316209398025549751226484846497691363960936566462701 : ℝ) / 3818511962890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 16) ≤ Real.exp (-(tested:ℝ) * (2.772588721200 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (16:ℝ) * (((3783869852401817061324115848271216078227242334216968157938927047363003402192514733403620889895906833657333916545661888543144231178797981922834543852379896110273558348194221929476508117983653876490316209398025549751226484846497691363960936566462701 : ℝ) / 3818511962890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (15.854845612000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_24 : (24:ℝ)^(1 - (tested:ℝ)) ≤ (23.750593201000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_24_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (24:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (3.178053829043 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (3.178053829043 : ℝ))) ^ m / (m.factorial : ℝ)) = ((25359300046536953662789494552442857058410904388723073933287230471937793636194196664652111955927605248229651924410125256832004506969367818897221884903124201246055824315019663416973933641275276565511830348023842186677170223248660656836032054410790914592188670401477096629900985745941 : ℝ) / 25625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (3.178053829043 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (3.178053829043 : ℝ)) ≤ ((25359300046536953662789494552442857058410904388723073933287230471937793636194196664652111955927605248229651924410125256832004506969367818897221884903124201246055824315019663416973933641275276565511830348023842186677170223248660656836032054410790914592188670401477096629900985745941 : ℝ) / 25625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 24) ≤ Real.exp (-(tested:ℝ) * (3.178053829043 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (24:ℝ) * (((25359300046536953662789494552442857058410904388723073933287230471937793636194196664652111955927605248229651924410125256832004506969367818897221884903124201246055824315019663416973933641275276565511830348023842186677170223248660656836032054410790914592188670401477096629900985745941 : ℝ) / 25625600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (23.750593201000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_32 : (32:ℝ)^(1 - (tested:ℝ)) ≤ (31.637526487000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_32_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (32:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (3.465735901500 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (3.465735901500 : ℝ))) ^ m / (m.factorial : ℝ)) = ((29649576181763000829528797665518030176645485255856808679995740822739058212580563977058961905312824807904159993255654972773231896645439431716790928856779644989645078498375264489466927304625159345442561508145234939008153682028627980565848080923243 : ℝ) / 29989273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (3.465735901500 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (3.465735901500 : ℝ)) ≤ ((29649576181763000829528797665518030176645485255856808679995740822739058212580563977058961905312824807904159993255654972773231896645439431716790928856779644989645078498375264489466927304625159345442561508145234939008153682028627980565848080923243 : ℝ) / 29989273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 32) ≤ Real.exp (-(tested:ℝ) * (3.465735901500 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (32:ℝ) * (((29649576181763000829528797665518030176645485255856808679995740822739058212580563977058961905312824807904159993255654972773231896645439431716790928856779644989645078498375264489466927304625159345442561508145234939008153682028627980565848080923243 : ℝ) / 29989273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (31.637526487000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP0_56 : (56:ℝ)^(1 - (tested:ℝ)) ≤ (55.263921597000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_56_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (56:ℝ) (by norm_num) (1 - (tested:ℝ))]
  rw [show (((1 - (tested:ℝ)) : ℝ) - 1) = -(tested:ℝ) by ring]
  have hb := Real.exp_bound (x := (-(tested:ℝ) * (4.025351689175 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, ((-(tested:ℝ) * (4.025351689175 : ℝ))) ^ m / (m.factorial : ℝ)) = ((2424429516741783325364781268869460281246571196315983364383510455552649147565396029154712984415724798228210801536546020461787946621329232960154845625106429693381069723839030245739520736021475082332494517145503321955954034473775779091440830340650618820562027657967 : ℝ) / 2456721293312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |((-(tested:ℝ) * (4.025351689175 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp (-(tested:ℝ) * (4.025351689175 : ℝ)) ≤ ((2424429516741783325364781268869460281246571196315983364383510455552649147565396029154712984415724798228210801536546020461787946621329232960154845625106429693381069723839030245739520736021475082332494517145503321955954034473775779091440830340650618820562027657967 : ℝ) / 2456721293312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp (-(tested:ℝ) * Real.log 56) ≤ Real.exp (-(tested:ℝ) * (4.025351689175 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hlo, hk, hc]
  have hnum : (56:ℝ) * (((2424429516741783325364781268869460281246571196315983364383510455552649147565396029154712984415724798228210801536546020461787946621329232960154845625106429693381069723839030245739520736021475082332494517145503321955954034473775779091440830340650618820562027657967 : ℝ) / 2456721293312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (55.263921597000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_1 : (1:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (1.000000001000 : ℝ) := by
  rw [Real.one_rpow]; norm_num

theorem hiP1_2 : (2:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (2.203153666000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_2_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (2:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (0.693147180800 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (0.693147180800 : ℝ))) ^ m / (m.factorial : ℝ)) = ((7330079988707836692821198389478826524572513765861979880120114209318118864110771718970858170188801017518485396333211822901685824628471509687633945361979466432130564902078708400084667300431931179487745431612334140591504355621444563012355425500983 : ℝ) / 6654170430276465894624867564166592615038098301738500595092773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (0.693147180800 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (0.693147180800 : ℝ)) ≤ ((7330079988707836692821198389478826524572513765861979880120114209318118864110771718970858170188801017518485396333211822901685824628471509687633945361979466432130564902078708400084667300431931179487745431612334140591504355621444563012355425500983 : ℝ) / 6654170430276465894624867564166592615038098301738500595092773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 2) ≤ Real.exp ((1/7 - (tested:ℝ)) * (0.693147180800 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (2:ℝ) * (((7330079988707836692821198389478826524572513765861979880120114209318118864110771718970858170188801017518485396333211822901685824628471509687633945361979466432130564902078708400084667300431931179487745431612334140591504355621444563012355425500983 : ℝ) / 6654170430276465894624867564166592615038098301738500595092773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (2.203153666000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_3 : (3:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (3.497140876000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_3_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (3:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (1.098612289154 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (1.098612289154 : ℝ))) ^ m / (m.factorial : ℝ)) = ((28617751676054059011773417813874056132014576074011271521276209243137434177045900768043167329348728476319240474231745493571081276984997684408838910198447119410504383682717831943162023634037238432944025167696041574905177095234293577603274395203035038683150471446540175005828745388549607500193 : ℝ) / 24549555790031146875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (1.098612289154 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (1.098612289154 : ℝ)) ≤ ((28617751676054059011773417813874056132014576074011271521276209243137434177045900768043167329348728476319240474231745493571081276984997684408838910198447119410504383682717831943162023634037238432944025167696041574905177095234293577603274395203035038683150471446540175005828745388549607500193 : ℝ) / 24549555790031146875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 3) ≤ Real.exp ((1/7 - (tested:ℝ)) * (1.098612289154 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (3:ℝ) * (((28617751676054059011773417813874056132014576074011271521276209243137434177045900768043167329348728476319240474231745493571081276984997684408838910198447119410504383682717831943162023634037238432944025167696041574905177095234293577603274395203035038683150471446540175005828745388549607500193 : ℝ) / 24549555790031146875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (3.497140876000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_4 : (4:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (4.853886076000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_4_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (4:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (1.386294361600 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (1.386294361600 : ℝ))) ^ m / (m.factorial : ℝ)) = ((2957023791308742172312984819732609219290737880785489885286146029285127855689872867087144995012085867933064601670442896585414896503728524899971743728483945681424808704994211314337853924369126762823903427767946533789208144232829662066276502949 : ℝ) / 2436829991556322959457348961486789287733678577296814182773232460021972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (1.386294361600 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (1.386294361600 : ℝ)) ≤ ((2957023791308742172312984819732609219290737880785489885286146029285127855689872867087144995012085867933064601670442896585414896503728524899971743728483945681424808704994211314337853924369126762823903427767946533789208144232829662066276502949 : ℝ) / 2436829991556322959457348961486789287733678577296814182773232460021972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 4) ≤ Real.exp ((1/7 - (tested:ℝ)) * (1.386294361600 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (4:ℝ) * (((2957023791308742172312984819732609219290737880785489885286146029285127855689872867087144995012085867933064601670442896585414896503728524899971743728483945681424808704994211314337853924369126762823903427767946533789208144232829662066276502949 : ℝ) / 2436829991556322959457348961486789287733678577296814182773232460021972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (4.853886076000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_5 : (5:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (6.259293763000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_5_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (5:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (1.609437912919 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (1.609437912919 : ℝ))) ^ m / (m.factorial : ℝ)) = ((755283794817140967446321769121085223190960302075311112863897796213104499996513359068375303067420045560773862966588992499988106475241551727776254443619557793184034194806069644023887468528403220706934743999407643026728312370447144847187711688080562514079126104512579711338718225441065227357352133 : ℝ) / 603329883095805465600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (1.609437912919 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (1.609437912919 : ℝ)) ≤ ((755283794817140967446321769121085223190960302075311112863897796213104499996513359068375303067420045560773862966588992499988106475241551727776254443619557793184034194806069644023887468528403220706934743999407643026728312370447144847187711688080562514079126104512579711338718225441065227357352133 : ℝ) / 603329883095805465600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 5) ≤ Real.exp ((1/7 - (tested:ℝ)) * (1.609437912919 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (5:ℝ) * (((755283794817140967446321769121085223190960302075311112863897796213104499996513359068375303067420045560773862966588992499988106475241551727776254443619557793184034194806069644023887468528403220706934743999407643026728312370447144847187711688080562514079126104512579711338718225441065227357352133 : ℝ) / 603329883095805465600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (6.259293763000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_6 : (6:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (7.704738741000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_6_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (6:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (1.791759469954 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (1.791759469954 : ℝ))) ^ m / (m.factorial : ℝ)) = ((94573956775137116652235974139923795130357558624843357678712247954915464596349121870955518194823494675707273285155062134575408089197755118528051001246614699362989352730507531810183950533291072563622690234040742387891855043276424480622003904927891510550183000141645863509079859789470608410979 : ℝ) / 73648667370093440625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (1.791759469954 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (1.791759469954 : ℝ)) ≤ ((94573956775137116652235974139923795130357558624843357678712247954915464596349121870955518194823494675707273285155062134575408089197755118528051001246614699362989352730507531810183950533291072563622690234040742387891855043276424480622003904927891510550183000141645863509079859789470608410979 : ℝ) / 73648667370093440625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 6) ≤ Real.exp ((1/7 - (tested:ℝ)) * (1.791759469954 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (6:ℝ) * (((94573956775137116652235974139923795130357558624843357678712247954915464596349121870955518194823494675707273285155062134575408089197755118528051001246614699362989352730507531810183950533291072563622690234040742387891855043276424480622003904927891510550183000141645863509079859789470608410979 : ℝ) / 73648667370093440625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (7.704738741000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_7 : (7:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (9.184351112000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_7_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (7:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (1.945910149776 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (1.945910149776 : ℝ))) ^ m / (m.factorial : ℝ)) = ((723334578290532228342495713493307994644734428646924398445507770047219939533379113900319816203639676147877248162611184435486746314110815570748735221831321675909358959657394215829873131718503257797115239795082623723340504810787234755813123506545281113563612461239132632433275929 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (1.945910149776 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (1.945910149776 : ℝ)) ≤ ((723334578290532228342495713493307994644734428646924398445507770047219939533379113900319816203639676147877248162611184435486746314110815570748735221831321675909358959657394215829873131718503257797115239795082623723340504810787234755813123506545281113563612461239132632433275929 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 7) ≤ Real.exp ((1/7 - (tested:ℝ)) * (1.945910149776 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (7:ℝ) * (((723334578290532228342495713493307994644734428646924398445507770047219939533379113900319816203639676147877248162611184435486746314110815570748735221831321675909358959657394215829873131718503257797115239795082623723340504810787234755813123506545281113563612461239132632433275929 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (9.184351112000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_8 : (8:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (10.693856903000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_8_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (8:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (2.079441542400 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (2.079441542400 : ℝ))) ^ m / (m.factorial : ℝ)) = ((109812880222450374313842754300176859441319572805398436160617619992996696337623866797971475691238172694382654030109211095904585727009857977424711007679545244635081336056239058910794203063456649434529764261939212196665613451015959691840135848389 : ℝ) / 82150252225635381415121821779834476728865411132574081420898437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (2.079441542400 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (2.079441542400 : ℝ)) ≤ ((109812880222450374313842754300176859441319572805398436160617619992996696337623866797971475691238172694382654030109211095904585727009857977424711007679545244635081336056239058910794203063456649434529764261939212196665613451015959691840135848389 : ℝ) / 82150252225635381415121821779834476728865411132574081420898437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 8) ≤ Real.exp ((1/7 - (tested:ℝ)) * (2.079441542400 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (8:ℝ) * (((109812880222450374313842754300176859441319572805398436160617619992996696337623866797971475691238172694382654030109211095904585727009857977424711007679545244635081336056239058910794203063456649434529764261939212196665613451015959691840135848389 : ℝ) / 82150252225635381415121821779834476728865411132574081420898437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (10.693856903000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_16 : (16:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (23.560210038000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_16_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (16:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (2.772588723200 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (2.772588723200 : ℝ))) ^ m / (m.factorial : ℝ)) = ((48668947369378095307371432670839115150646381421574374851220699442504110185483960108333310662134461259120541790488155505872831885831963500340668350877234084617182477091918944372846233660159682278710095370244938100420464711108285141833661 : ℝ) / 33051622064294745001320379794471425886144728967241945838395622558891773223876953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (2.772588723200 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (2.772588723200 : ℝ)) ≤ ((48668947369378095307371432670839115150646381421574374851220699442504110185483960108333310662134461259120541790488155505872831885831963500340668350877234084617182477091918944372846233660159682278710095370244938100420464711108285141833661 : ℝ) / 33051622064294745001320379794471425886144728967241945838395622558891773223876953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 16) ≤ Real.exp ((1/7 - (tested:ℝ)) * (2.772588723200 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (16:ℝ) * (((48668947369378095307371432670839115150646381421574374851220699442504110185483960108333310662134461259120541790488155505872831885831963500340668350877234084617182477091918944372846233660159682278710095370244938100420464711108285141833661 : ℝ) / 33051622064294745001320379794471425886144728967241945838395622558891773223876953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (23.560210038000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_24 : (24:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (37.397924090000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_24_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (24:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (3.178053831554 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (3.178053831554 : ℝ))) ^ m / (m.factorial : ℝ)) = ((43869517984278401006439740671935487558007933906645750719422399506378133536738874499665472435051068900413098782787119235735479113840596615176368451438710208935282477164157085472419725474598005003390495264899897276488208695653786966403785027402945124429132535625588668681274098111 : ℝ) / 28153125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (3.178053831554 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (3.178053831554 : ℝ)) ≤ ((43869517984278401006439740671935487558007933906645750719422399506378133536738874499665472435051068900413098782787119235735479113840596615176368451438710208935282477164157085472419725474598005003390495264899897276488208695653786966403785027402945124429132535625588668681274098111 : ℝ) / 28153125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 24) ≤ Real.exp ((1/7 - (tested:ℝ)) * (3.178053831554 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (24:ℝ) * (((43869517984278401006439740671935487558007933906645750719422399506378133536738874499665472435051068900413098782787119235735479113840596615176368451438710208935282477164157085472419725474598005003390495264899897276488208695653786966403785027402945124429132535625588668681274098111 : ℝ) / 28153125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (37.397924090000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_32 : (32:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (51.906763115000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_32_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (32:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (3.465735904000 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (3.465735904000 : ℝ))) ^ m / (m.factorial : ℝ)) = ((26526447225533460484436156527917298811393558289581825626756611694894181010441753726420128690654168194677936504692713255155542960154555089367025661782344558428960244720542765436750461277066211747186893019201854892912172314037066276502949 : ℝ) / 16353289249447442582630074525695818010717630386352539062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (3.465735904000 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (3.465735904000 : ℝ)) ≤ ((26526447225533460484436156527917298811393558289581825626756611694894181010441753726420128690654168194677936504692713255155542960154555089367025661782344558428960244720542765436750461277066211747186893019201854892912172314037066276502949 : ℝ) / 16353289249447442582630074525695818010717630386352539062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 32) ≤ Real.exp ((1/7 - (tested:ℝ)) * (3.465735904000 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (32:ℝ) * (((26526447225533460484436156527917298811393558289581825626756611694894181010441753726420128690654168194677936504692713255155542960154555089367025661782344558428960244720542765436750461277066211747186893019201854892912172314037066276502949 : ℝ) / 16353289249447442582630074525695818010717630386352539062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (51.906763115000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

theorem hiP1_56 : (56:ℝ)^(1 - (tested:ℝ) + 1/7) ≤ (98.216136531000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_56_bounds
  have hk : (0:ℝ) < (tested:ℝ) := by norm_num [tested]
  have hc : (0:ℝ) < 1/7 - (tested:ℝ) := by norm_num [tested]
  rw [rpow_eq_mul_exp (56:ℝ) (by norm_num) (1 - (tested:ℝ) + 1/7)]
  rw [show (((1 - (tested:ℝ) + 1/7) : ℝ) - 1) = (1/7 - (tested:ℝ)) by ring]
  have hb := Real.exp_bound (x := ((1/7 - (tested:ℝ)) * (4.025351692176 : ℝ))) (by norm_num [tested]) (n := 14) (by norm_num)
  have hp : (∑ m ∈ Finset.range 14, (((1/7 - (tested:ℝ)) * (4.025351692176 : ℝ))) ^ m / (m.factorial : ℝ)) = ((966904559080437404128909486546370642728357508076172043676873996585735239896929169434349125913650535315791524012119370592388442280624174277912201716340697466632981215560086171257084636636905587648672006958922724759389499017093065479754869865199116570019491734342217667572290729 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num [tested]
  rw [hp] at hb
  have herr : |(((1/7 - (tested:ℝ)) * (4.025351692176 : ℝ)))| ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤ (1e-12 : ℝ) := by norm_num [tested]
  have b1 : Real.exp ((1/7 - (tested:ℝ)) * (4.025351692176 : ℝ)) ≤ ((966904559080437404128909486546370642728357508076172043676873996585735239896929169434349125913650535315791524012119370592388442280624174277912201716340697466632981215560086171257084636636905587648672006958922724759389499017093065479754869865199116570019491734342217667572290729 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12 := by
    have hstep := (abs_le.mp hb).2; linarith only [hstep, herr]
  have m1 : Real.exp ((1/7 - (tested:ℝ)) * Real.log 56) ≤ Real.exp ((1/7 - (tested:ℝ)) * (4.025351692176 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [hhi, hk, hc]
  have hnum : (56:ℝ) * (((966904559080437404128909486546370642728357508076172043676873996585735239896929169434349125913650535315791524012119370592388442280624174277912201716340697466632981215560086171257084636636905587648672006958922724759389499017093065479754869865199116570019491734342217667572290729 : ℝ) / 551301010417586212497553788125514984130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) + 1e-12) ≤ (98.216136531000 : ℝ) := by norm_num
  nlinarith only [b1, m1, hnum]

end
end Pr6453

theorem solution :
    (6:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (5.964766572000 : ℝ) ∧
      (7:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (6.955369182000 : ℝ) ∧
      (8:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (7.945505142000 : ℝ) ∧
      (16:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (15.854845612000 : ℝ) ∧
      (24:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (23.750593201000 : ℝ) ∧
      (32:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (31.637526487000 : ℝ) ∧
      (56:ℝ)^(1 - (Pr6453.tested:ℝ)) ≤ (55.263921597000 : ℝ) ∧
      (1:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (1.000000001000 : ℝ) ∧
      (2:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (2.203153666000 : ℝ) ∧
      (3:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (3.497140876000 : ℝ) ∧
      (4:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (4.853886076000 : ℝ) ∧
      (5:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (6.259293763000 : ℝ) ∧
      (6:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (7.704738741000 : ℝ) ∧
      (7:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (9.184351112000 : ℝ) ∧
      (8:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (10.693856903000 : ℝ) ∧
      (16:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (23.560210038000 : ℝ) ∧
      (24:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (37.397924090000 : ℝ) ∧
      (32:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (51.906763115000 : ℝ) ∧
      (56:ℝ)^(1 - (Pr6453.tested:ℝ) + 1/7) ≤ (98.216136531000 : ℝ) :=
  ⟨Pr6453.hiP0_6, Pr6453.hiP0_7, Pr6453.hiP0_8, Pr6453.hiP0_16, Pr6453.hiP0_24, Pr6453.hiP0_32, Pr6453.hiP0_56, Pr6453.hiP1_1, Pr6453.hiP1_2, Pr6453.hiP1_3, Pr6453.hiP1_4, Pr6453.hiP1_5, Pr6453.hiP1_6, Pr6453.hiP1_7, Pr6453.hiP1_8, Pr6453.hiP1_16, Pr6453.hiP1_24, Pr6453.hiP1_32, Pr6453.hiP1_56⟩
