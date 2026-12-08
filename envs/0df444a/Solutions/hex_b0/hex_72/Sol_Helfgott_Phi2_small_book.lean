-- Prove2me | solution 1 for Helfgott.Phi2_small_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T15:02:49.754687+00:00
-- url     : https://prove2.me/submissions/88851a0e-83da-4c4a-be02-7cbc7dbe717a

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
set_option maxHeartbeats 1000000

open Finset Real Filter MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim


/-- `q/φ(q) = ∏_{p ∣ q} p/(p−1)`. -/
theorem div_totient_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / Nat.totient q = ∏ p ∈ q.primeFactors, ((p : ℝ) / (p - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors q
  have h' : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      q * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]; congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hP : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hP.ne']
  linarith

/-- The `p/(p−1)` factors decrease. -/
theorem frac_anti {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    (a : ℝ) / (a - 1) ≤ (b : ℝ) / (b - 1) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Exchange: a set of `k` primes has `∏ p/(p−1)` at most, and product at least, those of the first
`k` primes. -/
theorem exch (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, ((p : ℝ) / (p - 1)) ≤
        ∏ i ∈ range P.card, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) ∧
      ∏ i ∈ range P.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ P, p := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a.Prime := hP a (mem_insert_self a s)
    have ih := ih (fun p hp => hP p (mem_insert_of_mem hp))
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    -- `a ≥ nth (card s)`
    have hcount : s.card < Nat.count Nat.Prime (a + 1) := by
      rw [Nat.count_eq_card_filter_range]
      have : insert a s ⊆ (range (a + 1)).filter (fun x => Nat.Prime x) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨mem_range.2 (by omega), ha⟩
        · exact mem_filter.2 ⟨mem_range.2 (by have := hlt x hx; omega),
            hP x (mem_insert_of_mem hx)⟩
      have := card_le_card this
      rw [card_insert_of_notMem has] at this
      omega
    have hnth : Nat.nth Nat.Prime s.card ≤ a := by
      have := Nat.nth_lt_of_lt_count hcount; omega
    have hn2 : 2 ≤ Nat.nth Nat.Prime s.card := (Nat.prime_nth_prime _).two_le
    rw [card_insert_of_notMem has, prod_insert has, prod_insert has, prod_range_succ, prod_range_succ]
    constructor
    · have h1 := frac_anti hn2 hnth
      have h0 : (0 : ℝ) ≤ (a : ℝ) / (a - 1) := by
        have : (1 : ℝ) < a := by exact_mod_cast ha.one_lt
        exact div_nonneg (by linarith) (by linarith)
      have h0' : (0 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) / (p - 1)) := by
        refine prod_nonneg fun p hp => ?_
        have : (1 : ℝ) < p := by exact_mod_cast (hP p (mem_insert_of_mem hp)).one_lt
        exact div_nonneg (by linarith) (by linarith)
      calc (a : ℝ) / (a - 1) * ∏ p ∈ s, ((p : ℝ) / (p - 1)) ≤
            (Nat.nth Nat.Prime s.card : ℝ) / (Nat.nth Nat.Prime s.card - 1) *
              ∏ i ∈ range s.card, ((Nat.nth Nat.Prime i : ℝ) / (Nat.nth Nat.Prime i - 1)) :=
            mul_le_mul h1 ih.1 h0' (by
              have : (2 : ℝ) ≤ Nat.nth Nat.Prime s.card := by exact_mod_cast hn2
              exact div_nonneg (by linarith) (by linarith))
        _ = _ := by ring
    · calc (∏ i ∈ range s.card, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime s.card ≤
            (∏ p ∈ s, p) * a := Nat.mul_le_mul ih.2 hnth
        _ = a * ∏ p ∈ s, p := by ring

end TernaryGoldbach.Prelim

namespace Helfgott

open Finset Real Filter MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

/-- Taylor polynomial of degree 6. -/
noncomputable def taylor6 (f : ℝ) : ℝ := 1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24 + f ^ 5 / 120 + f ^ 6 / 720

/-- `exp(n + f) ≤ e₊ⁿ (T₆(f) + f⁷/4410)` for `0 ≤ f ≤ 1`. -/
theorem exp_le_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    Real.exp (n + f) ≤ 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) := by
  have h := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  have e : Real.exp (n + f) = Real.exp 1 ^ n * Real.exp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have he := Real.exp_one_lt_d9
  have hn : Real.exp 1 ^ n ≤ 2.7182818286 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
  have hf : Real.exp f ≤ taylor6 f + f ^ 7 / 4410 := by
    refine h.trans (le_of_eq ?_)
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (Real.exp_pos _).le (by positivity)

/-- `e₋ⁿ T₆(f) ≤ exp(n + f)` for `0 ≤ f`. -/
theorem exp_ge_aux (n : ℕ) {f : ℝ} (h0 : 0 ≤ f) :
    2.7182818283 ^ n * taylor6 f ≤ Real.exp (n + f) := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  have e : Real.exp (n + f) = Real.exp 1 ^ n * Real.exp f := by rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have he := Real.exp_one_gt_d9
  have hn : 2.7182818283 ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
  have hf : taylor6 f ≤ Real.exp f := by
    refine le_trans (le_of_eq ?_) h
    simp only [taylor6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e]
  exact mul_le_mul hn hf (by unfold taylor6; positivity) (pow_nonneg (Real.exp_pos 1).le n)

/-- Numerical upper bound for a logarithm: `log z ≤ n + f` if `z ≤ e₋ⁿ T₆(f)`. -/
theorem log_le_num {z : ℝ} (n : ℕ) (f : ℝ) (hz : 0 < z) (h0 : 0 ≤ f)
    (h : z ≤ 2.7182818283 ^ n * taylor6 f) : Real.log z ≤ n + f := by
  rw [Real.log_le_iff_le_exp hz]; exact h.trans (exp_ge_aux n h0)

/-- Numerical lower bound for a logarithm: `n + f ≤ log z` if `e₊ⁿ (T₆(f) + f⁷/4410) ≤ z`. -/
theorem le_log_num {z : ℝ} (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) : (n : ℝ) + f ≤ Real.log z := by
  have hz : 0 < z := lt_of_lt_of_le (by unfold taylor6; positivity) h
  rw [Real.le_log_iff_exp_le hz]; exact (exp_le_aux n h0 h1).trans h


theorem nth_prime_of_count {p i : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp

theorem nth_primes :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
    Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
    Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23 ∧
    Nat.nth Nat.Prime 9 = 29 ∧ Nat.nth Nat.Prime 10 = 31 ∧ Nat.nth Nat.Prime 11 = 37 := by
  refine ⟨nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide),
    nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide),
    nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide),
    nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide),
    nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide),
    nth_prime_of_count (by norm_num) (by decide), nth_prime_of_count (by norm_num) (by decide)⟩

theorem prod_le_prod₀ {s : Finset ℕ} {f g : ℕ → ℝ} (h0 : ∀ a ∈ s, 0 ≤ f a)
    (h : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := Finset.prod_le_prod h0 h
theorem f1p_pos (p : ℕ) : 0 < f1p p := by
  unfold f1p
  rcases Nat.lt_or_ge p 2 with h | h
  · interval_cases p <;> simp
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
    apply div_pos (by positivity)
    have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    positivity

theorem f1q_pos (q : ℕ) : 0 < f1q q := prod_pos fun p _ => f1p_pos p

theorem qphi_pos {q : ℕ} (hq : 1 ≤ q) : 0 < (q : ℝ) / Nat.totient q := by
  have : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have : (0 : ℝ) < q := by exact_mod_cast hq
  positivity
/-! ### `f₁(p)` via cube roots -/

theorem f1p_eq {p : ℕ} (hp : 2 ≤ p) :
    f1p p = (1 + 1 / ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) /
      (1 + ((p : ℝ) ^ (1 / 3 : ℝ) + ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have e1 : (p : ℝ) ^ (2 / 3 : ℝ) = ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have e2 : (p : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [Real.rpow_neg hp0.le, e1, inv_eq_one_div]
  unfold f1p; rw [e1, e2]

/-- `f₁(p) ≤ (1 + 1/u²)/(1 + (u + u²)/(p(p−1)))` for `0 < u`, `u³ ≤ p`. -/
theorem f1p_le_of {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu0 : 0 < u) (hu : u ^ 3 ≤ p) :
    f1p p ≤ (1 + 1 / u ^ 2) / (1 + (u + u ^ 2) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set v := (p : ℝ) ^ (1 / 3 : ℝ)
  have huv : u ≤ v := by
    calc u = (u ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      _ ≤ v := Real.rpow_le_rpow (by positivity) hu (by norm_num)
  have hv0 : 0 < v := by linarith
  rw [f1p_eq hp]
  have hpp : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  apply div_le_div₀ (by positivity)
  · have : 1 / v ^ 2 ≤ 1 / u ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  · positivity
  · have : u + u ^ 2 ≤ v + v ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right this hpp.le
    linarith

/-- `f₁(p) ≤ 1 + p^{−2/3}`. -/
theorem f1p_le_one_add {p : ℕ} (hp : 2 ≤ p) : f1p p ≤ 1 + (p : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold f1p
  apply div_le_self (by positivity)
  have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have : 0 ≤ ((p : ℝ) ^ (1 / 3 : ℝ) + (p : ℝ) ^ (2 / 3 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    positivity
  linarith

/-! ### `ĝ` -/

theorem ghat_of_gt {p : ℕ} (hp : 31 < p) :
    gHatQ p = (p : ℝ) / (p - 1) * (1 + (p : ℝ) ^ (-(2 / 3 : ℝ))) := by
  unfold gHatQ
  repeat rw [ite_eq_right (by omega)]

theorem gp_le_ghat {p : ℕ} (hp : p.Prime) : gp p ≤ gHatQ p := by
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge 31 p with h | h
  · -- `p > 31`
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    rw [ghat_of_gt h]; unfold gp
    exact mul_le_mul_of_nonneg_left (f1p_le_one_add hp2) (div_nonneg (by linarith) (by linarith))
  · -- `p ≤ 31`: the explicit values
    have key : ∀ (u : ℝ), 0 < u → u ^ 3 ≤ p → ∀ (U : ℝ),
        (p : ℝ) / (p - 1) * ((1 + 1 / u ^ 2) / (1 + (u + u ^ 2) / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ U →
        gp p ≤ U := by
      intro u hu0 hu U hU
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      unfold gp
      exact (mul_le_mul_of_nonneg_left (f1p_le_of hp2 hu0 hu)
        (div_nonneg (by linarith) (by linarith))).trans hU
    interval_cases p
    all_goals try (exfalso; revert hp; decide)
    · exact (key 1.259921 (by norm_num) (by norm_num) 1.39953 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 1.442249 (by norm_num) (by norm_num) 1.39953 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 1.709975 (by norm_num) (by norm_num) 1.36194 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 1.912931 (by norm_num) (by norm_num) 1.3115 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 2.223980 (by norm_num) (by norm_num) 1.24148 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 2.351334 (by norm_num) (by norm_num) 1.21777 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 2.571281 (by norm_num) (by norm_num) 1.18326 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 2.668401 (by norm_num) (by norm_num) 1.17031 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 2.843866 (by norm_num) (by norm_num) 1.14988 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 3.072316 (by norm_num) (by norm_num) 1.12806 (by norm_num)).trans (by norm_num [gHatQ])
    · exact (key 3.141380 (by norm_num) (by norm_num) 1.12235 (by norm_num)).trans (by norm_num [gHatQ])

/-- `ĝ(p) ≤ 1.1208` for `p ≥ 37`. -/
theorem ghat_tail_le {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) / (p - 1) * (1 + (p : ℝ) ^ (-(2 / 3 : ℝ))) ≤ 1.1208 := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) / (p - 1) ≤ 37 / 36 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : (p : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 0.0905 := by
    have h37 : (11.06 : ℝ) ≤ (37 : ℝ) ^ (2 / 3 : ℝ) := by
      calc (11.06 : ℝ) = ((11.06 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((37 : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = (37 : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have : (37 : ℝ) ^ (2 / 3 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hp' (by norm_num)
    rw [Real.rpow_neg (by linarith), ← one_div]
    calc 1 / (p : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 11.06 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ ≤ 0.0905 := by norm_num
  have h0 : 0 ≤ (p : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  calc (p : ℝ) / (p - 1) * (1 + (p : ℝ) ^ (-(2 / 3 : ℝ))) ≤ 37 / 36 * (1 + 0.0905) :=
        mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
    _ ≤ 1.1208 := by norm_num

theorem ghat_tail_anti {a b : ℕ} (hb : 37 ≤ b) (hab : b ≤ a) :
    (a : ℝ) / (a - 1) * (1 + (a : ℝ) ^ (-(2 / 3 : ℝ))) ≤
      (b : ℝ) / (b - 1) * (1 + (b : ℝ) ^ (-(2 / 3 : ℝ))) := by
  have hb' : (37 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  have h1 := TernaryGoldbach.Prelim.frac_anti (by omega : 2 ≤ b) hab
  have h2 : (a : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (b : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hab' (by norm_num)
  exact mul_le_mul h1 (by linarith) (by positivity) (div_nonneg (by linarith) (by linarith))

theorem one_le_ghat (p : ℕ) : 1 ≤ gHatQ p := by
  unfold gHatQ
  split_ifs <;> try norm_num
  rename_i h
  have hp : (31 : ℝ) < p := by exact_mod_cast (by omega : 31 < p)
  have h1 : 1 ≤ (p : ℝ) / (p - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  nlinarith

set_option maxHeartbeats 2000000 in
theorem ghat_anti {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : b ≤ a) : gHatQ a ≤ gHatQ b := by
  rcases Nat.lt_or_ge 31 b with hb31 | hb31
  · -- both `> 31`, so both `≥ 37`
    have hb37 : 37 ≤ b := by
      by_contra h; interval_cases b <;> norm_num at hb
    have ha31 : 31 < a := by omega
    rw [ghat_of_gt ha31, ghat_of_gt hb31]
    exact ghat_tail_anti hb37 hab
  · rcases Nat.lt_or_ge 31 a with ha31 | ha31
    · -- `b ≤ 31 < a`
      have ha37 : 37 ≤ a := by
        by_contra h; interval_cases a <;> norm_num at ha
      have h1 : gHatQ a ≤ 1.1208 := by
        rw [ghat_of_gt ha31]; exact ghat_tail_le ha37
      have h2 : 1.12235 ≤ gHatQ b := by
        unfold gHatQ; split_ifs <;> norm_num
      linarith
    · unfold gHatQ
      split_ifs <;> first | omega | norm_num

theorem lpQ_le {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    (lpQ p : ℝ) ≤ Real.log p := by
  have u := fun (z : ℝ) (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) => le_log_num (z := z) n f h0 h1 h
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (lpQ 2 : ℝ) = 0.693146 by norm_num [lpQ]]
    have := u 2 0 0.693146 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith
  · rw [show (lpQ 3 : ℝ) = 1.098612 by norm_num [lpQ]]
    have := u 3 1 0.098612 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith
  · rw [show (lpQ 5 : ℝ) = 1.609437 by norm_num [lpQ]]
    have := u 5 1 0.609437 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith
  · rw [show (lpQ 7 : ℝ) = 1.945909 by norm_num [lpQ]]
    have := u 7 1 0.945909 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith
  · rw [show (lpQ 11 : ℝ) = 2.397895 by norm_num [lpQ]]
    have := u 11 2 0.397895 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith
  · rw [show (lpQ 13 : ℝ) = 2.564949 by norm_num [lpQ]]
    have := u 13 2 0.564949 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    push_cast at this; linarith

theorem f1p_le_fupQ {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    f1p p ≤ (fupQ p : ℝ) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine (f1p_le_of (by norm_num) (u := 1.2599) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num
  · refine (f1p_le_of (by norm_num) (u := 1.4422) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num
  · refine (f1p_le_of (by norm_num) (u := 1.7099) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num
  · refine (f1p_le_of (by norm_num) (u := 1.9129) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num
  · refine (f1p_le_of (by norm_num) (u := 2.2239) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num
  · refine (f1p_le_of (by norm_num) (u := 2.3513) (by norm_num) (by norm_num)).trans ?_
    simp only [fupQ]; norm_num

theorem gf_prime {p : ℕ} (hp : p.Prime) : gf p = 1 / ((p : ℝ) - 1) := by
  unfold gf
  rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  push_cast [Nat.cast_sub hp.one_lt.le]; ring


theorem Gq_eq (q : ℕ) (R : ℝ) :
    Gq q R = ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q), gf r := rfl

theorem exch_gen (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hanti : ∀ a b : ℕ, a.Prime → b.Prime → b ≤ a → f a ≤ f b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, f p ≤ ∏ i ∈ range P.card, f (Nat.nth Nat.Prime i) ∧
      ∑ p ∈ P, f p ≤ ∑ i ∈ range P.card, f (Nat.nth Nat.Prime i) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a.Prime := hP a (mem_insert_self a s)
    have ih := ih (fun p hp => hP p (mem_insert_of_mem hp))
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcount : s.card < Nat.count Nat.Prime (a + 1) := by
      rw [Nat.count_eq_card_filter_range]
      have : insert a s ⊆ (range (a + 1)).filter (fun x => Nat.Prime x) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨mem_range.2 (by omega), ha⟩
        · exact mem_filter.2 ⟨mem_range.2 (by have := hlt x hx; omega),
            hP x (mem_insert_of_mem hx)⟩
      have := card_le_card this
      rw [card_insert_of_notMem has] at this
      omega
    have hnth : Nat.nth Nat.Prime s.card ≤ a := by
      have := Nat.nth_lt_of_lt_count hcount; omega
    have h1 := hanti a _ ha (Nat.prime_nth_prime _) hnth
    rw [card_insert_of_notMem has, prod_insert has, sum_insert has, prod_range_succ, sum_range_succ]
    constructor
    · rw [mul_comm]
      exact mul_le_mul ih.1 h1 (hf0 _) (prod_nonneg fun _ _ => hf0 _)
    · linarith [ih.2]

/-! ### `λ(q)` via the first `k` primes -/

theorem qphi_f1q_eq {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / Nat.totient q * f1q q = ∏ p ∈ q.primeFactors, gp p := by
  rw [TernaryGoldbach.Prelim.div_totient_eq_prod hq, f1q, ← prod_mul_distrib]; rfl


/-!
# [H, Prop 12.2.4] with `c₊ = 2`, part 5: `n ≤ 3`

For `n ≤ 3`, `G_q(n)` depends only on whether `2 ∣ q` and `3 ∣ q`, and `log sq ≥ log(10⁵/(n + 1))`.
Write the primes of `q` as `{2, 3} ∩ P` and `P'` (primes `≥ 5`, `k = |P'| ≤ 8`). By the exchange
argument applied to `P' ∪ {2, 3}`, the products over `P'` are at most those over the `k` primes
`5, 7, 11, …`, and `∏_{P'} p` is at least their product. A finite rational check (`smallOK`)
finishes.
-/

open Real Finset


/-- `G_q(n)` for `n ≤ 3`. -/
theorem gf_one' : gf 1 = 1 := by simp [gf]

theorem Gq_small {q n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    Gq q n = (Gsm n (decide (2 ∣ q)) (decide (3 ∣ q)) : ℝ) := by
  rw [Gq_eq, Nat.floor_natCast]
  have c2 : Nat.Coprime 2 q ↔ ¬ 2 ∣ q := Nat.Prime.coprime_iff_not_dvd Nat.prime_two
  have c3 : Nat.Coprime 3 q ↔ ¬ 3 ∣ q := Nat.Prime.coprime_iff_not_dvd Nat.prime_three
  have g2 : gf 2 = 1 := by rw [gf_prime Nat.prime_two]; norm_num
  have g3 : gf 3 = 1 / 2 := by rw [gf_prime Nat.prime_three]; norm_num
  interval_cases n
  · rw [show Icc 1 1 = {1} by rfl, filter_singleton, ite_eq_left (Nat.coprime_one_left q)]
    simp [Gsm, gf_one']
  · rw [show Icc 1 2 = {1, 2} by rfl, filter_insert, filter_singleton, ite_eq_left (Nat.coprime_one_left q)]
    by_cases h2 : 2 ∣ q
    · rw [ite_eq_right (fun h => (c2.1 h) h2)]; simp [Gsm, gf_one', h2]
    · rw [ite_eq_left (c2.2 h2)]; simp [Gsm, gf_one', g2, h2]
  · rw [show Icc 1 3 = {1, 2, 3} by rfl, filter_insert, filter_insert, filter_singleton,
      ite_eq_left (Nat.coprime_one_left q)]
    by_cases h2 : 2 ∣ q <;> by_cases h3 : 3 ∣ q
    · rw [ite_eq_right (fun h => (c2.1 h) h2), ite_eq_right (fun h => (c3.1 h) h3)]; simp [Gsm, gf_one', h2, h3]
    · rw [ite_eq_right (fun h => (c2.1 h) h2), ite_eq_left (c3.2 h3)]; simp [Gsm, gf_one', g3, h2, h3]
    · rw [ite_eq_left (c2.2 h2), ite_eq_right (fun h => (c3.1 h) h3)]; simp [Gsm, gf_one', g2, h2, h3]
    · rw [ite_eq_left (c2.2 h2), ite_eq_left (c3.2 h3)]
      simp [Gsm, gf_one', g2, g3, h2, h3]; norm_num

/-! ### The primes of `q` below `5` -/

theorem mem_low {q p : ℕ} (hq : q ≠ 0) :
    p ∈ q.primeFactors.filter (· < 5) ↔ (p = 2 ∧ 2 ∣ q) ∨ (p = 3 ∧ 3 ∣ q) := by
  rw [mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hpq, -⟩, h5⟩
    have := hp.two_le
    interval_cases p
    · exact Or.inl ⟨rfl, hpq⟩
    · exact Or.inr ⟨rfl, hpq⟩
    · exact absurd hp (by decide)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨⟨Nat.prime_two, h, hq⟩, by norm_num⟩
    · exact ⟨⟨Nat.prime_three, h, hq⟩, by norm_num⟩

theorem low_subset {q : ℕ} (hq : q ≠ 0) : q.primeFactors.filter (· < 5) ⊆ {2, 3} := by
  intro p hp
  rcases (mem_low hq).1 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- A product over the primes of `q` below `5`. -/
theorem prod_low {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℝ) :
    ∏ p ∈ q.primeFactors.filter (· < 5), f p =
      (if 2 ∣ q then f 2 else 1) * (if 3 ∣ q then f 3 else 1) := by
  rw [← inter_eq_right.2 (low_subset hq), ← prod_ite_mem, prod_insert (by decide), prod_singleton]
  congr 1
  · by_cases h : 2 ∣ q
    · rw [ite_eq_left ((mem_low hq).2 (Or.inl ⟨rfl, h⟩)), ite_eq_left h]
    · rw [ite_eq_right (fun hm => by rcases (mem_low hq).1 hm with ⟨-, h'⟩ | ⟨h3, -⟩ <;> omega), ite_eq_right h]
  · by_cases h : 3 ∣ q
    · rw [ite_eq_left ((mem_low hq).2 (Or.inr ⟨rfl, h⟩)), ite_eq_left h]
    · rw [ite_eq_right (fun hm => by rcases (mem_low hq).1 hm with ⟨h2, -⟩ | ⟨-, h'⟩ <;> omega), ite_eq_right h]

theorem sum_low {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℝ) :
    ∑ p ∈ q.primeFactors.filter (· < 5), f p =
      (if 2 ∣ q then f 2 else 0) + (if 3 ∣ q then f 3 else 0) := by
  rw [← inter_eq_right.2 (low_subset hq), ← sum_ite_mem, sum_insert (by decide), sum_singleton]
  congr 1
  · by_cases h : 2 ∣ q
    · rw [ite_eq_left ((mem_low hq).2 (Or.inl ⟨rfl, h⟩)), ite_eq_left h]
    · rw [ite_eq_right (fun hm => by rcases (mem_low hq).1 hm with ⟨-, h'⟩ | ⟨h3, -⟩ <;> omega), ite_eq_right h]
  · by_cases h : 3 ∣ q
    · rw [ite_eq_left ((mem_low hq).2 (Or.inr ⟨rfl, h⟩)), ite_eq_left h]
    · rw [ite_eq_right (fun hm => by rcases (mem_low hq).1 hm with ⟨h2, -⟩ | ⟨-, h'⟩ <;> omega), ite_eq_right h]

/-! ### The primes `≥ 5`: shifted exchange -/

/-- The primes of `q` that are `≥ 5`. -/
theorem high_prime {q p : ℕ} (hp : p ∈ highP q) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1

theorem high_ge5 {q p : ℕ} (hp : p ∈ highP q) : 5 ≤ p := by
  have := (mem_filter.1 hp).2; omega

theorem disj_high (q : ℕ) : Disjoint (highP q) {2, 3} := by
  rw [disjoint_left]; intro p hp h23
  have := high_ge5 hp
  simp only [mem_insert, mem_singleton] at h23; omega

theorem card_T (q : ℕ) : (highP q ∪ {2, 3}).card = (highP q).card + 2 := by
  rw [card_union_of_disjoint (disj_high q)]; rfl

theorem T_prime (q : ℕ) : ∀ p ∈ highP q ∪ {2, 3}, p.Prime := by
  intro p hp
  rcases mem_union.1 hp with h | h
  · exact high_prime h
  · simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three

theorem nth01 : Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 := by
  obtain ⟨h0, h1, -⟩ := nth_primes; exact ⟨h0, h1⟩

/-- The shifted exchange: for `f` antitone and positive on the primes,
`∏_{P'} f ≤ ∏_{i < k} f(p_{i+2})`. -/
theorem exch_high (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (h23 : 0 < f 2 * f 3)
    (hanti : ∀ a b : ℕ, a.Prime → b.Prime → b ≤ a → f a ≤ f b) (q : ℕ) :
    ∏ p ∈ highP q, f p ≤ ∏ x ∈ range (highP q).card, f (Nat.nth Nat.Prime (2 + x)) := by
  have h := (exch_gen f hf0 hanti _ (T_prime q)).1
  rw [card_T, add_comm, prod_range_add, prod_union (disj_high q), prod_insert (by decide),
    prod_singleton, prod_range_succ, prod_range_one, nth01.1, nth01.2] at h
  rw [mul_comm (f 2 * f 3)] at h
  exact le_of_mul_le_mul_right h h23

theorem exch_high_nat (q : ℕ) :
    ∏ x ∈ range (highP q).card, Nat.nth Nat.Prime (2 + x) ≤ ∏ p ∈ highP q, p := by
  have h := (TernaryGoldbach.Prelim.exch _ (T_prime q)).2
  rw [card_T, add_comm, prod_range_add, prod_union (disj_high q), prod_insert (by decide),
    prod_singleton, prod_range_succ, prod_range_one, nth01.1, nth01.2] at h
  omega

theorem ratio_anti : ∀ a b : ℕ, a.Prime → b.Prime → b ≤ a →
    (a : ℝ) / (a - 1) ≤ (b : ℝ) / (b - 1) := by
  intro a b ha hb hab
  have ha1 : (1 : ℝ) < a := by exact_mod_cast ha.one_lt
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb.one_lt
  have : (b : ℝ) ≤ a := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem high_card_le {q : ℕ} (hq1 : 1 ≤ q) (hq : q < 22000000000) : (highP q).card ≤ 8 := by
  by_contra h
  push Not at h
  have h1 := exch_high_nat q
  have h2 : ∏ p ∈ highP q, p ≤ q := by
    refine Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans ?_)
    exact Nat.prod_primeFactors_dvd q
  have h3 : ∏ x ∈ range 9, Nat.nth Nat.Prime (2 + x) ≤ ∏ x ∈ range (highP q).card,
      Nat.nth Nat.Prime (2 + x) := by
    exact Finset.prod_le_prod_of_subset_of_one_le (s := range 9) (t := range (highP q).card)
      (f := fun x => Nat.nth Nat.Prime (2 + x)) (range_subset_range.2 h)
      (fun i _ => Nat.zero_le _) (fun i _ _ => (Nat.prime_nth_prime (2 + i)).one_lt.le)
  obtain ⟨-, -, h2', h3', h4', h5', h6', h7', h8', h9', h10', -⟩ := nth_primes
  simp only [prod_range_succ, range_zero, prod_empty, h2', h3', h4', h5', h6', h7', h8', h9', h10',
    show 2 + 0 = 2 from rfl] at h3
  norm_num at h3
  omega

/-! ### Tables for `5, 7, …, 29` -/

theorem prod_first5 (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ 8) :
    ∏ x ∈ range k, f (Nat.nth Nat.Prime (2 + x)) = ((primes5.take k).map f).prod := by
  obtain ⟨-, -, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := nth_primes
  interval_cases k <;>
    simp [prod_range_succ, primes5, h2, h3, h4, h5, h6, h7, h8, h9] <;> ring

theorem prod_first5_nat {k : ℕ} (hk : k ≤ 8) :
    ∏ x ∈ range k, Nat.nth Nat.Prime (2 + x) = (primes5.take k).prod := by
  obtain ⟨-, -, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := nth_primes
  interval_cases k <;> simp [prod_range_succ, primes5, h2, h3, h4, h5, h6, h7, h8, h9]

/-- `gHatQ` on `5, …, 29`. -/
theorem ghQ_eq {p : ℕ} (hp : p ∈ primes5) : gHatQ p = (ghQ p : ℝ) := by
  simp only [primes5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [gHatQ, ghQ]

theorem lp5Q_le {p : ℕ} (hp : p ∈ primes5) : (lp5Q p : ℝ) ≤ Real.log p := by
  have u := fun (z : ℝ) (n : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (h : 2.7182818286 ^ n * (taylor6 f + f ^ 7 / 4410) ≤ z) => le_log_num (z := z) n f h0 h1 h
  simp only [primes5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := u 5 1 0.609437 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 7 1 0.945909 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 11 2 0.397895 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 13 2 0.564949 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 17 2 0.833212 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 19 2 0.944438 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 23 3 0.135494 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith
  · have := u 29 3 0.367295 (by norm_num) (by norm_num) (by unfold taylor6; norm_num)
    norm_num [lp5Q]; push_cast at this; linarith

/-! ### The finite check -/

theorem smallOK : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∀ d2 d3 : Bool, ∀ k ∈ range 9,
    smallQ n d2 d3 k ≤ 0 := by decide +kernel

/-! ### Lists -/

theorem list_cast_prod (l : List ℕ) (g : ℕ → ℚ) :
    (((l.map g).prod : ℚ) : ℝ) = (l.map (fun p => (g p : ℝ))).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem list_cast_sum (l : List ℕ) (g : ℕ → ℚ) :
    (((l.map g).sum : ℚ) : ℝ) = (l.map (fun p => (g p : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem take_sub (k : ℕ) : ∀ p ∈ primes5.take k, p ∈ primes5 := fun _p hp => List.mem_of_mem_take hp

theorem Lq5_le (k : ℕ) : (Lq5 k : ℝ) ≤ Real.log ((primes5.take k).prod : ℕ) := by
  rw [Lq5, list_cast_sum]
  have : ∀ l : List ℕ, (∀ p ∈ l, p ∈ primes5) →
      (l.map (fun p => (lp5Q p : ℝ))).sum ≤ Real.log (l.prod : ℕ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      have ha := h a (List.mem_cons_self ..)
      have hpos : ∀ p ∈ a :: t, 0 < p := fun p hp => by
        have := h p hp
        simp only [primes5, List.mem_cons, List.not_mem_nil, or_false] at this; omega
      have ht0' : 0 < t.prod := List.prod_pos fun p hp => hpos p (List.mem_cons_of_mem _ hp)
      have ht0 : (0 : ℝ) < ((t.prod : ℕ) : ℝ) := by exact_mod_cast ht0'
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hpos a (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul]
      rw [Real.log_mul ha0.ne' ht0.ne']
      have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      linarith [lp5Q_le ha]
  exact this _ (take_sub k)

/-! ### `n ≤ 3` -/

set_option maxHeartbeats 1000000 in
/-- **`Φ(q, n, max(log q, log(10⁵/(n+1)))) ≤ 0`** for `n ≤ 3`, `q < 2.2·10¹⁰`. -/
theorem Phi2_small {q n : ℕ} (hq1 : 1 ≤ q) (hq : q < 22000000000) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    Phi2 q n (max (Real.log q) (Real.log (1e5 / ((n : ℝ) + 1)))) ≤ 0 := by
  have hq0 : q ≠ 0 := by omega
  set k := (highP q).card with hkdef
  have hk := high_card_le hq1 hq
  have hS := smallOK n (by simp; omega) (decide (2 ∣ q)) (decide (3 ∣ q)) k
    (mem_range.2 (by omega))
  have hS' : ((smallQ n (decide (2 ∣ q)) (decide (3 ∣ q)) k : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hS
  set P := q.primeFactors
  have hsplit : ∀ f : ℕ → ℝ, ∏ p ∈ P, f p =
      (∏ p ∈ P.filter (· < 5), f p) * ∏ p ∈ highP q, f p := fun f =>
    (prod_filter_mul_prod_filter_not P (· < 5) f).symm
  -- `K`
  have hK : (q : ℝ) / Nat.totient q = ((if 2 ∣ q then (2 : ℝ) else 1) * (if 3 ∣ q then 3 / 2 else 1)) *
      ∏ p ∈ highP q, ((p : ℝ) / (p - 1)) := by
    rw [TernaryGoldbach.Prelim.div_totient_eq_prod hq1, hsplit, prod_low hq0]; norm_num
  have hKh : ∏ p ∈ highP q, ((p : ℝ) / (p - 1)) ≤ (Mq k : ℝ) := by
    refine (exch_high (fun p => (p : ℝ) / (p - 1)) (fun n => ?_) (by norm_num) ratio_anti q).trans
      (le_of_eq ?_)
    · rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n <;> simp
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h
        exact div_nonneg (by linarith) (by linarith)
    · have e := prod_first5 (fun p : ℕ => (p : ℝ) / (p - 1)) hk
      rw [e, Mq, list_cast_prod]
      congr 1
      exact List.map_congr_left fun p _ => by push_cast; rfl
  have hKh0 : 0 ≤ ∏ p ∈ highP q, ((p : ℝ) / (p - 1)) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (high_prime hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  -- `K f₁`
  have hKF : (q : ℝ) / Nat.totient q * f1q q = ((if 2 ∣ q then gp 2 else 1) * (if 3 ∣ q then gp 3 else 1)) *
      ∏ p ∈ highP q, gp p := by
    rw [qphi_f1q_eq hq1, hsplit, prod_low hq0]
  have hgp0 : ∀ n, 0 ≤ gp n := fun n => by
    unfold gp
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (f1p_pos n).le
  have hFh : ∏ p ∈ highP q, gp p ≤ (Nq k : ℝ) := by
    have h1 : ∏ p ∈ highP q, gp p ≤ ∏ p ∈ highP q, gHatQ p :=
      prod_le_prod₀ (fun p _ => hgp0 p) fun p hp => gp_le_ghat (high_prime hp)
    refine h1.trans ((exch_high gHatQ (fun n => by linarith [one_le_ghat n])
      (by nlinarith [one_le_ghat 2, one_le_ghat 3]) (fun a b ha hb hab => ghat_anti ha hb hab) q).trans
      (le_of_eq ?_))
    rw [prod_first5 _ hk, Nq, list_cast_prod]
    congr 1
    exact List.map_congr_left fun p hp => ghQ_eq (take_sub k p hp)
  have hFh0 : 0 ≤ ∏ p ∈ highP q, gp p := prod_nonneg fun p _ => hgp0 p
  have g2 : gp 2 ≤ 2 * (fupQ 2 : ℝ) := by
    have := f1p_le_fupQ (p := 2) (Or.inl rfl); unfold gp; norm_num; linarith
  have g3 : gp 3 ≤ 3 / 2 * (fupQ 3 : ℝ) := by
    have := f1p_le_fupQ (p := 3) (Or.inr (Or.inl rfl)); unfold gp; norm_num; linarith
  -- `S`
  have hSq : Sq q = ((if 2 ∣ q then Real.log 2 / 2 else 0) + (if 3 ∣ q then Real.log 3 / 3 else 0)) +
      ∑ p ∈ highP q, Real.log p / p := by
    unfold Sq
    rw [← sum_filter_add_sum_filter_not P (· < 5), sum_low hq0]; simp only [Nat.cast_ofNat]; rfl
  have hSh : 0 ≤ ∑ p ∈ highP q, Real.log p / p := sum_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (high_prime hp).one_lt.le
    exact div_nonneg (Real.log_nonneg this) (by linarith)
  have l2 := lpQ_le (p := 2) (Or.inl rfl)
  have l3 := lpQ_le (p := 3) (Or.inr (Or.inl rfl))
  have e2 : (lpQ 2 : ℝ) = 0.693146 := by norm_num [lpQ]
  have e3 : (lpQ 3 : ℝ) = 1.098612 := by norm_num [lpQ]
  rw [e2] at l2; rw [e3] at l3
  -- `log q`
  have hlq : Real.log ((if 2 ∣ q then (2 : ℝ) else 1) * (if 3 ∣ q then 3 else 1)) +
      (Lq5 k : ℝ) ≤ Real.log q := by
    set A : ℝ := (if 2 ∣ q then (2 : ℝ) else 1) * (if 3 ∣ q then 3 else 1)
    set B : ℝ := (((primes5.take k).prod : ℕ) : ℝ)
    have h1 : (primes5.take k).prod ≤ ∏ p ∈ highP q, p := by
      rw [← prod_first5_nat hk]; exact exch_high_nat q
    have h1' : B ≤ ∏ p ∈ highP q, (p : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).2 h1; rw [Nat.cast_prod] at this; exact this
    have hP : ∏ p ∈ P, (p : ℝ) ≤ q := by
      have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q))
      rw [Nat.cast_prod] at this; exact this
    rw [hsplit, prod_low hq0] at hP
    simp only [Nat.cast_ofNat] at hP
    have hA0 : (0 : ℝ) < A := by simp only [A]; split_ifs <;> norm_num
    have hB0 : (0 : ℝ) < B := by
      have : 0 < (primes5.take k).prod := List.prod_pos fun p hp => by
        have := take_sub k p hp
        simp only [primes5, List.mem_cons, List.not_mem_nil, or_false] at this; omega
      simp only [B]; exact_mod_cast this
    have h2 : A * B ≤ q := by
      have := mul_le_mul_of_nonneg_left h1' hA0.le
      linarith
    have hLB := Lq5_le k
    have := Real.log_le_log (mul_pos hA0 hB0) h2
    rw [Real.log_mul hA0.ne' hB0.ne'] at this
    linarith
  -- `n`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn3' : (n3Q n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧ (lnQ n : ℝ) ≤ Real.log n ∧
      (ellQ n : ℝ) ≤ Real.log (1e5 / ((n : ℝ) + 1)) := by
    have u := fun (z : ℝ) (m : ℕ) (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1)
      (h : 2.7182818286 ^ m * (taylor6 f + f ^ 7 / 4410) ≤ z) => le_log_num (z := z) m f h0 h1 h
    have cube : ∀ (v : ℝ) (m : ℝ), 0 ≤ v → v ^ 3 ≤ m → v ≤ m ^ (1 / 3 : ℝ) := by
      intro v m hv hm
      calc v = (v ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
        _ ≤ m ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hm (by norm_num)
    interval_cases n
    · refine ⟨by norm_num [n3Q], by norm_num [lnQ], ?_⟩
      have := u (1e5 / ((1 : ℕ) + 1 : ℝ)) 10 0.819777 (by norm_num) (by norm_num)
        (by unfold taylor6; norm_num)
      norm_num [ellQ] at this ⊢; linarith
    · refine ⟨by norm_num [n3Q]; exact cube _ _ (by norm_num) (by norm_num), by norm_num [lnQ]; linarith, ?_⟩
      have := u (1e5 / ((2 : ℕ) + 1 : ℝ)) 10 0.414313 (by norm_num) (by norm_num)
        (by unfold taylor6; norm_num)
      norm_num [ellQ] at this ⊢; linarith
    · refine ⟨by norm_num [n3Q]; exact cube _ _ (by norm_num) (by norm_num), by norm_num [lnQ]; linarith, ?_⟩
      have := u (1e5 / ((3 : ℕ) + 1 : ℝ)) 10 0.126631 (by norm_num) (by norm_num)
        (by unfold taylor6; norm_num)
      norm_num [ellQ] at this ⊢; linarith
  obtain ⟨hc3, hlnn, hell⟩ := hn3'
  have hn3pos : (0 : ℝ) < n3Q n := by unfold n3Q; split_ifs <;> norm_num
  have hG := Gq_small (q := q) hn1 hn3
  have hG0 : (0 : ℝ) ≤ Gsm n (decide (2 ∣ q)) (decide (3 ∣ q)) := by
    unfold Gsm; push_cast; split_ifs <;> norm_num
  -- assemble
  have hKF0 := mul_pos (qphi_pos hq1) (f1q_pos q)
  have hcoef : 0.1768 * ((q : ℝ) / Nat.totient q) * f1q q / (n : ℝ) ^ (1 / 3 : ℝ) ≤
      0.1768 * ((q : ℝ) / Nat.totient q * f1q q) / (n3Q n : ℝ) := by
    rw [mul_assoc]; exact div_le_div_of_nonneg_left (by positivity) hn3pos hc3
  set L := max (Real.log q) (Real.log (1e5 / ((n : ℝ) + 1)))
  have hL1 : Real.log (1e5 / ((n : ℝ) + 1)) ≤ L := le_max_right _ _
  have hL2 : Real.log q ≤ L := le_max_left _ _
  unfold Phi2
  rw [hG]
  set K23 : ℝ := (if 2 ∣ q then (2 : ℝ) else 1) * (if 3 ∣ q then 3 / 2 else 1)
  set Z23 : ℝ := (if 2 ∣ q then 2 * (fupQ 2 : ℝ) else 1) * (if 3 ∣ q then 3 / 2 * (fupQ 3 : ℝ) else 1)
  set S23 : ℝ := (if 2 ∣ q then (0.693146 : ℝ) / 2 else 0) + (if 3 ∣ q then (1.098612 : ℝ) / 3 else 0)
  set L23 : ℝ := (if 2 ∣ q then (0.693146 : ℝ) else 0) + (if 3 ∣ q then (1.098612 : ℝ) else 0)
  set Gs : ℝ := ((Gsm n (decide (2 ∣ q)) (decide (3 ∣ q)) : ℚ) : ℝ)
  have hK23 : 0 ≤ K23 := by simp only [K23]; split_ifs <;> norm_num
  have hKG : (q : ℝ) / Nat.totient q * Gs ≤ K23 * (Mq k : ℝ) * Gs := by
    rw [hK]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKh hK23) hG0
  have hlow : (if 2 ∣ q then gp 2 else 1) * (if 3 ∣ q then gp 3 else 1) ≤ Z23 := by
    have f2 : (0 : ℝ) ≤ gp 2 := hgp0 2
    have f3 : (0 : ℝ) ≤ gp 3 := hgp0 3
    simp only [Z23]; split_ifs <;> nlinarith
  have hZ0 : 0 ≤ Z23 := le_trans (by have := hgp0 2; have := hgp0 3; split_ifs <;> positivity) hlow
  have hKF2 : (q : ℝ) / Nat.totient q * f1q q ≤ Z23 * (Nq k : ℝ) := by
    rw [hKF]
    exact mul_le_mul hlow hFh hFh0 hZ0
  have hcoef2 : 0.1768 * ((q : ℝ) / Nat.totient q) * f1q q / (n : ℝ) ^ (1 / 3 : ℝ) ≤
      0.1768 * (Z23 * (Nq k : ℝ)) / (n3Q n : ℝ) := by
    refine hcoef.trans (div_le_div_of_nonneg_right (by linarith) hn3pos.le)
  have hS23 : S23 ≤ Sq q := by
    rw [hSq]
    have : S23 ≤ (if 2 ∣ q then Real.log 2 / 2 else 0) + (if 3 ∣ q then Real.log 3 / 3 else 0) := by
      simp only [S23]; split_ifs <;> linarith
    linarith
  have hL23 : L23 ≤ Real.log ((if 2 ∣ q then (2 : ℝ) else 1) * (if 3 ∣ q then 3 else 1)) := by
    simp only [L23]
    split_ifs
    · rw [Real.log_mul (by norm_num) (by norm_num)]; linarith
    · simp; linarith
    · simp; linarith
    · simp
  have hLm : max (ellQ n : ℝ) (L23 + Lq5 k) ≤ L :=
    max_le (hell.trans hL1) (by linarith)
  have hfin : ((smallQ n (decide (2 ∣ q)) (decide (3 ∣ q)) k : ℚ) : ℝ) =
      K23 * (Mq k : ℝ) * Gs + 0.1768 * (Z23 * (Nq k : ℝ)) / (n3Q n : ℝ) - (lnQ n : ℝ) - 1.3325822 -
        0.6586 * S23 - 0.3414 * max (ellQ n : ℝ) (L23 + Lq5 k) - 0.6674177 := by
    simp only [smallQ, K23, Z23, S23, L23, Gs]
    by_cases h2 : 2 ∣ q <;> by_cases h3 : 3 ∣ q <;> simp [h2, h3] <;> ring
  rw [hfin] at hS'
  have hmax : 0.3414 * max (ellQ n : ℝ) (L23 + Lq5 k) ≤ 0.3414 * L := by linarith
  linarith


theorem Phi2_small_root_check : True := trivial

end Helfgott

theorem solution {q n : ℕ} (hq1 : 1 ≤ q) (hq : q < 22000000000) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    Helfgott.Phi2 q n (max (Real.log q) (Real.log (1e5 / ((n : ℝ) + 1)))) ≤ 0 :=
  Helfgott.Phi2_small hq1 hq hn1 hn3
