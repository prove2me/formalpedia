-- Prove2me | solution 1 for AdiabaticQPE.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:03:29.493939+00:00
-- url     : https://prove2.me/submissions/3279f429-cf17-46bc-be97-4ffc3dc6a121

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

open AdiabaticQPE

/-- `ℓ(n) = [log(n + e)]^q`. -/
private noncomputable def ell' (q : ℝ) (n : ℕ) : ℝ := Real.log ((n : ℝ) + Real.exp 1) ^ q

private lemma log_ge_one (n : ℕ) : 1 ≤ Real.log ((n : ℝ) + Real.exp 1) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma ell_ge_one (q : ℝ) (hq : 0 ≤ q) (n : ℕ) : 1 ≤ ell' q n :=
  Real.one_le_rpow (log_ge_one n) hq

private lemma ell_mono (q : ℝ) (hq : 0 ≤ q) {m n : ℕ} (h : m ≤ n) : ell' q m ≤ ell' q n := by
  unfold ell'
  apply Real.rpow_le_rpow (by linarith [log_ge_one m]) _ hq
  apply Real.log_le_log (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

private lemma Mw_eq (q : ℝ) (n : ℕ) : Mw q n = (n.factorial : ℝ) * ell' q n ^ n := by
  unfold Mw ell'
  rw [Real.rpow_mul (by linarith [log_ge_one n]), Real.rpow_natCast]

private lemma choose_le_shift (n k a b : ℕ) : n.choose k ≤ (n + a + b).choose (k + a) := by
  have h1 : n.choose k ≤ (n + a).choose (k + a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      calc n.choose k ≤ (n + a).choose (k + a) := ih
        _ ≤ (n + a).choose (k + a) + (n + a).choose (k + a + 1) := Nat.le_add_right _ _
        _ = (n + (a + 1)).choose (k + (a + 1)) := by
          rw [show n + (a + 1) = (n + a) + 1 by ring, show k + (a + 1) = (k + a) + 1 by ring,
            Nat.choose_succ_succ]
  exact h1.trans (Nat.choose_le_choose _ (by omega))

/-- The factorial part of (22). -/
private lemma fact_part (a b r l : ℕ) (hl : l ≤ r) :
    r.choose l * (a + l).factorial * (b + r - l).factorial ≤ (a + b + r).factorial := by
  have hk : a + l ≤ a + b + r := by omega
  have e := Nat.choose_mul_factorial_mul_factorial hk
  rw [show a + b + r - (a + l) = b + r - l by omega] at e
  rw [← e]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have := choose_le_shift r l a b
  rw [show r + a + b = a + b + r by ring, show l + a = a + l by ring] at this
  exact this

/-- The factorial part of (23). -/
private lemma fact_part_multi {p : ℕ} (as rs : Fin p → ℕ) (s : Finset (Fin p)) :
    Nat.multinomial s rs * ∏ j ∈ s, (as j + rs j).factorial ≤
      (∑ j ∈ s, as j + ∑ j ∈ s, rs j).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Nat.multinomial_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.sum_insert hi]
    set A := ∑ j ∈ s, as j
    set R := ∑ j ∈ s, rs j
    have hk : as i + rs i ≤ as i + A + (rs i + R) := by omega
    have e := Nat.choose_mul_factorial_mul_factorial hk
    rw [show as i + A + (rs i + R) - (as i + rs i) = A + R by omega] at e
    rw [← e]
    have hc : (rs i + R).choose (rs i) ≤ (as i + A + (rs i + R)).choose (as i + rs i) := by
      have := choose_le_shift (rs i + R) (rs i) (as i) A
      rw [show rs i + R + as i + A = as i + A + (rs i + R) by ring,
        show rs i + as i = as i + rs i by ring] at this
      exact this
    calc (rs i + R).choose (rs i) * Nat.multinomial s rs *
          ((as i + rs i).factorial * ∏ j ∈ s, (as j + rs j).factorial)
        = (rs i + R).choose (rs i) * (as i + rs i).factorial *
            (Nat.multinomial s rs * ∏ j ∈ s, (as j + rs j).factorial) := by ring
      _ ≤ (as i + A + (rs i + R)).choose (as i + rs i) * (as i + rs i).factorial *
            (A + R).factorial := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) ih

theorem solution (q : ℝ) (hq : 1 < q) :
    ∃ CM : ℝ, 1 ≤ CM ∧
      (∀ a b r l : ℕ, l ≤ r →
        (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r)) ∧
      (∀ (p : ℕ) (as rs : Fin p → ℕ),
        (Nat.multinomial Finset.univ rs : ℝ) * ∏ j, Mw q (as j + rs j) ≤
          CM ^ (∑ j, as j + ∑ j, rs j + p) * Mw q (∑ j, as j + ∑ j, rs j)) ∧
      (∀ N : ℕ, 1 ≤ N →
        Mw q (N + 1) ≤ CM ^ N * ((N : ℝ) * Real.log ((N : ℝ) + Real.exp 1) ^ q) ^ N) := by
  have hq0 : 0 ≤ q := by linarith
  set u : ℝ := (2 : ℝ) ^ q with hu_def
  set w : ℝ := (3 : ℝ) ^ q with hw_def
  have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) hq0
  have hw : 1 ≤ w := Real.one_le_rpow (by norm_num) hq0
  have hCM1 : (1 : ℝ) ≤ 2 * u ^ 3 * w := by
    have h1 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    nlinarith
  have hell0 : ∀ n, 0 ≤ ell' q n := fun n => le_trans zero_le_one (ell_ge_one q hq0 n)
  have hMw0 : ∀ n, 0 ≤ Mw q n := fun n => by rw [Mw_eq]; exact mul_nonneg (by positivity) (pow_nonneg (hell0 n) _)
  refine ⟨2 * u ^ 3 * w, hCM1, ?_, ?_, ?_⟩
  · intro a b r l hl
    have hfact : ((r.choose l : ℕ) : ℝ) * ((a + l).factorial : ℝ) * ((b + r - l).factorial : ℝ) ≤
        ((a + b + r).factorial : ℝ) := by exact_mod_cast fact_part a b r l hl
    have hℓ1 : ell' q (a + l) ^ (a + l) ≤ ell' q (a + b + r) ^ (a + l) :=
      pow_le_pow_left₀ (hell0 _) (ell_mono q hq0 (by omega)) _
    have hℓ2 : ell' q (b + r - l) ^ (b + r - l) ≤ ell' q (a + b + r) ^ (b + r - l) :=
      pow_le_pow_left₀ (hell0 _) (ell_mono q hq0 (by omega)) _
    have hpow : ell' q (a + b + r) ^ (a + l) * ell' q (a + b + r) ^ (b + r - l) =
        ell' q (a + b + r) ^ (a + b + r) := by
      rw [← pow_add]; congr 1; omega
    calc (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l)
        = (((r.choose l : ℕ) : ℝ) * ((a + l).factorial : ℝ) * ((b + r - l).factorial : ℝ)) *
            (ell' q (a + l) ^ (a + l) * ell' q (b + r - l) ^ (b + r - l)) := by
          rw [Mw_eq, Mw_eq]; ring
      _ ≤ ((a + b + r).factorial : ℝ) *
            (ell' q (a + b + r) ^ (a + l) * ell' q (a + b + r) ^ (b + r - l)) :=
          mul_le_mul hfact (mul_le_mul hℓ1 hℓ2 (pow_nonneg (hell0 _) _) (pow_nonneg (hell0 _) _))
            (mul_nonneg (pow_nonneg (hell0 _) _) (pow_nonneg (hell0 _) _)) (by positivity)
      _ = Mw q (a + b + r) := by rw [hpow, Mw_eq]
      _ ≤ (2 * u ^ 3 * w) ^ (a + b + r + 1) * Mw q (a + b + r) :=
          le_mul_of_one_le_left (hMw0 _) (one_le_pow₀ hCM1)
  · intro p as rs
    set n := ∑ j, as j + ∑ j, rs j with hn
    have hfact : (Nat.multinomial Finset.univ rs : ℝ) * ∏ j, ((as j + rs j).factorial : ℝ) ≤
        (n.factorial : ℝ) := by
      have := fact_part_multi as rs Finset.univ
      exact_mod_cast this
    have hle : ∀ j, as j + rs j ≤ n := by
      intro j
      have h1 : as j ≤ ∑ j, as j := Finset.single_le_sum (fun i _ => Nat.zero_le (as i)) (Finset.mem_univ j)
      have h2 : rs j ≤ ∑ j, rs j := Finset.single_le_sum (fun i _ => Nat.zero_le (rs i)) (Finset.mem_univ j)
      omega
    have hℓ : ∏ j, ell' q (as j + rs j) ^ (as j + rs j) ≤ ell' q n ^ n := by
      calc ∏ j, ell' q (as j + rs j) ^ (as j + rs j) ≤ ∏ j, ell' q n ^ (as j + rs j) :=
            Finset.prod_le_prod (fun j _ => pow_nonneg (hell0 _) _)
              (fun j _ => pow_le_pow_left₀ (hell0 _) (ell_mono q hq0 (hle j)) _)
        _ = ell' q n ^ (∑ j, (as j + rs j)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = ell' q n ^ n := by rw [Finset.sum_add_distrib]
    calc (Nat.multinomial Finset.univ rs : ℝ) * ∏ j, Mw q (as j + rs j)
        = ((Nat.multinomial Finset.univ rs : ℝ) * ∏ j, ((as j + rs j).factorial : ℝ)) *
            ∏ j, ell' q (as j + rs j) ^ (as j + rs j) := by
          simp only [Mw_eq, Finset.prod_mul_distrib]; ring
      _ ≤ (n.factorial : ℝ) * ell' q n ^ n :=
          mul_le_mul hfact hℓ (Finset.prod_nonneg (fun j _ => pow_nonneg (hell0 _) _))
            (by positivity)
      _ = Mw q n := (Mw_eq q n).symm
      _ ≤ (2 * u ^ 3 * w) ^ (n + p) * Mw q n :=
          le_mul_of_one_le_left (hMw0 _) (one_le_pow₀ hCM1)
  · intro N hN
    set L : ℝ := Real.log ((N : ℝ) + Real.exp 1) with hL
    have hL1 : 1 ≤ L := log_ge_one N
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    -- ℓ(N+1) ≤ 2^q ℓ(N)
    have hL'L : Real.log (((N + 1 : ℕ) : ℝ) + Real.exp 1) ≤ 2 * L := by
      have h1 : Real.log (((N + 1 : ℕ) : ℝ) + Real.exp 1) ≤ Real.log (2 * ((N : ℝ) + Real.exp 1)) := by
        apply Real.log_le_log (by positivity)
        push_cast
        linarith
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    have hℓ' : ell' q (N + 1) ≤ u * ell' q N := by
      unfold ell'
      calc Real.log (((N + 1 : ℕ) : ℝ) + Real.exp 1) ^ q ≤ (2 * L) ^ q :=
            Real.rpow_le_rpow (by linarith [log_ge_one (N + 1)]) hL'L hq0
        _ = u * L ^ q := Real.mul_rpow (by norm_num) (by linarith)
    -- ℓ(N) ≤ 3^q (2^q)^N
    have hL3 : L ≤ 3 * (2 : ℝ) ^ N := by
      have h1 : L ≤ (N : ℝ) + Real.exp 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      nlinarith
    have hℓN : ell' q N ≤ w * u ^ N := by
      unfold ell'
      calc L ^ q ≤ (3 * (2 : ℝ) ^ N) ^ q := Real.rpow_le_rpow (by linarith) hL3 hq0
        _ = w * ((2 : ℝ) ^ N) ^ q := Real.mul_rpow (by norm_num) (by positivity)
        _ = w * u ^ N := by
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num), mul_comm (N : ℝ) q,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
    -- (N+1)! ≤ 2^N N^N
    have hfact : (((N + 1).factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ N * (N : ℝ) ^ N := by
      have h3 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      have h4 : (N + 1).factorial ≤ 2 ^ N * N ^ N := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul h3 (Nat.factorial_le_pow N)
      exact_mod_cast h4
    set ℓ := ell' q N with hℓdef
    have hℓ0 : 0 ≤ ℓ := hell0 N
    have hupow : u ^ (2 * N + 1) ≤ u ^ (3 * N) := pow_le_pow_right₀ hu (by omega)
    have hwpow : w ≤ w ^ N := le_self_pow₀ hw (by omega)
    calc Mw q (N + 1) = (((N + 1).factorial : ℕ) : ℝ) * ell' q (N + 1) ^ (N + 1) := Mw_eq q (N + 1)
      _ ≤ ((2 : ℝ) ^ N * (N : ℝ) ^ N) * (u * ℓ) ^ (N + 1) :=
          mul_le_mul hfact (pow_le_pow_left₀ (hell0 _) hℓ' _) (pow_nonneg (hell0 _) _)
            (by positivity)
      _ = (2 : ℝ) ^ N * (N : ℝ) ^ N * ℓ ^ N * (u ^ (N + 1) * ℓ) := by ring
      _ ≤ (2 : ℝ) ^ N * (N : ℝ) ^ N * ℓ ^ N * (u ^ (N + 1) * (w * u ^ N)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hℓN (by positivity)
      _ = (2 : ℝ) ^ N * (N : ℝ) ^ N * ℓ ^ N * (u ^ (2 * N + 1) * w) := by ring
      _ ≤ (2 : ℝ) ^ N * (N : ℝ) ^ N * ℓ ^ N * (u ^ (3 * N) * w ^ N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hupow hwpow (by linarith) (by positivity)
      _ = (2 * u ^ 3 * w) ^ N * ((N : ℝ) * ℓ) ^ N := by ring
      _ = (2 * u ^ 3 * w) ^ N * ((N : ℝ) * Real.log ((N : ℝ) + Real.exp 1) ^ q) ^ N := rfl
