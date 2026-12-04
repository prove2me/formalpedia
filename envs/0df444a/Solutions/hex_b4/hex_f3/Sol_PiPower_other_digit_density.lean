-- Prove2me | solution 1 for PiPower.other_digit_density
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:56.711598+00:00
-- url     : https://prove2.me/submissions/3547bde6-95a4-44ad-9f0e-cd478db6391f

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

private theorem changeCount_succ (x : ℝ) (b n : ℕ) :
    changeCount x b (n+1) = changeCount x b n +
      if fractionalDigit x b n ≠ fractionalDigit x b (n+1) then 1 else 0 := by
  by_cases h : fractionalDigit x b n = fractionalDigit x b (n+1) <;>
    simp [changeCount, Finset.range_add_one, Finset.filter_insert, h]

private theorem log_count_bound {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b)
    {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, Real.log n ≤ D + a * changeCount x b n := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (run_end_bound hb hx (Real.one_lt_exp_iff.mpr ha))
  let t := T + 1
  have step {j N : ℕ} (hj : t ≤ j) (hle : j ≤ N)
      (hr : ∀ k, j ≤ k → k ≤ N → fractionalDigit x b k = fractionalDigit x b j) :
      Real.log (N+1 : ℕ) ≤ Real.log (j:ℝ) + a := by
    have h := hT j (by dsimp [t] at hj; omega) (N+1-j) (by omega)
      (fun k hk => hr _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega : j ≤ N+1)] at h
    have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by dsimp [t] at hj; omega)
    apply le_trans (Real.log_le_log (by positivity) h.le)
    rw [Real.log_mul (Real.exp_pos _).ne' hjp.ne', Real.log_exp, add_comm]
  have inv (N : ℕ) (hN : t ≤ N) : ∃ j, t ≤ j ∧ j ≤ N ∧
      (∀ k, j ≤ k → k ≤ N → fractionalDigit x b k = fractionalDigit x b j) ∧
      Real.log (j:ℝ) ≤ Real.log (t:ℝ) + a * changeCount x b N := by
    induction N, hN using Nat.le_induction with
    | base => exact ⟨t, le_rfl, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1],
        by exact le_add_of_nonneg_right (by positivity)⟩
    | succ N hN ih =>
      obtain ⟨j, htj, hjN, hr, hc⟩ := ih
      rw [changeCount_succ]
      by_cases hd : fractionalDigit x b N = fractionalDigit x b (N+1)
      · simp only [hd, ne_self_iff_false, ite_false, add_zero]
        refine ⟨j, htj, by omega, ?_, hc⟩
        intro k hk hk'
        by_cases hkN : k ≤ N
        · exact hr k hk hkN
        · obtain rfl : k = N+1 := by omega
          exact hd.symm.trans (hr _ hjN le_rfl)
      · simp only [if_pos hd, Nat.cast_add, Nat.cast_one]
        refine ⟨N+1, by omega, le_rfl, fun k h1 h2 => by rw [le_antisymm h2 h1], ?_⟩
        have := step htj hjN hr
        linarith
  refine ⟨Real.log (t:ℝ) + a, ?_⟩
  filter_upwards [eventually_ge_atTop t] with N hN
  obtain ⟨j, htj, hjN, hr, hc⟩ := inv N hN
  have hs := step htj hjN hr
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [t] at hN; omega)
  have hm := Real.log_le_log hp (show (N:ℝ) ≤ ((N+1:ℕ):ℝ) by simp)
  linarith

private theorem changes_le_other (x : ℝ) (b : ℕ) (d : ℤ) (n : ℕ) :
    changeCount x b n ≤ 2 * otherDigitCount x b d n +
      if fractionalDigit x b n = d then 0 else 1 := by
  induction n with
  | zero => simp [changeCount, otherDigitCount]
  | succ n ih =>
    rw [changeCount_succ]
    unfold otherDigitCount at *
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs at * <;> simp_all <;> omega

private theorem density_of_log_bound {f : ℕ → ℕ}
    (h : ∀ a : ℝ, 0 < a → ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log n ≤ D + a * f n) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let K := max B 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨D, hD⟩ := h (1/(2*K)) (by positivity)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hD, hlog.eventually_gt_atTop (max (2*D) 0)] with n hn hbig
  change max (2*D) 0 < Real.log n at hbig
  have hpos := (le_max_right _ _).trans_lt hbig
  have h2 := (le_max_left _ _).trans_lt hbig
  apply (le_max_left B 1).trans
  apply (le_div_iff₀ hpos).mpr
  have hhalf : Real.log n / 2 ≤ (f n : ℝ)/(2*K) := by
    rw [div_eq_inv_mul]
    linarith [show (1/(2*K)) * f n = (f n : ℝ)/(2*K) by ring]
  have := (le_div_iff₀ (show 0 < 2*K by positivity)).mp hhalf
  linarith
end DigitProofs
open DigitProofs
theorem solution {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (hx : ScaledBound x b) (d : ℤ) :
    Tendsto (fun n : ℕ => (otherDigitCount x b d n : ℝ)/Real.log n) atTop atTop := by
  apply density_of_log_bound
  intro a ha
  obtain ⟨D, hD⟩ := log_count_bound hb hx (half_pos ha)
  refine ⟨D+a/2, ?_⟩
  filter_upwards [hD] with n hn
  have h := changes_le_other x b d n
  have h' : changeCount x b n ≤ 2 * otherDigitCount x b d n + 1 := by split_ifs at h <;> omega
  have hc : (changeCount x b n : ℝ) ≤ 2 * (otherDigitCount x b d n : ℝ) + 1 := by exact_mod_cast h'
  nlinarith [mul_le_mul_of_nonneg_left hc (half_pos ha).le]
