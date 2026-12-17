-- Prove2me | solution 1 for Erdos4.uniformPrimeError_le_four_mul_div_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:31:52.421736+00:00
-- url     : https://prove2.me/submissions/fc5a484e-019f-4c65-9ff6-5eb61c08c7df

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

set_option autoImplicit false

open Finset Real ArithmeticFunction
open ElliottHalberstam
open Nat.Prime
open scoped BigOperators

namespace Erdos4

/-- The literal natural-cutoff supremum used by the stopped m7 artifact. -/
noncomputable def uniformPrimeError (x q : ℕ) : ℝ :=
  ⨆ t : {t : ℕ // t ≤ x}, ElliottHalberstam.E t q

lemma primeCountingMod_le_primeCounting (n q : ℕ) (a : ZMod q) :
    primeCountingMod n q a ≤ Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, primeCountingMod]
  exact card_filter_le _ _

lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    #(Nat.primesLE n) ≤ #(Ioc 0 n) := by
      apply card_le_card
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact mem_Ioc.mpr ⟨hp.2.pos, hp.1⟩
    _ = n := by simp

lemma primeCountingMod_eq (N q : ℕ) (a : ZMod q) :
    primeCountingMod N q a = #{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = a ∧ m.Prime} := by
  rw [primeCountingMod]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.pos, h1⟩, h3, h2⟩,
    fun ⟨⟨_, h1⟩, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

lemma card_class_le (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by
  have hinj : Set.InjOn (fun m ↦ m / q) ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ) := by
    intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    have hmod : m % q = m' % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hm.2.trans hm'.2.symm)
    simp only at h
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod m' q, h, hmod]
  have hmaps : ∀ m ∈ ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ),
      m / q ∈ range (n / q + 1) := by
    intro m hm
    rw [mem_filter, mem_Ioc] at hm
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2))
  simpa using card_le_card_of_injOn _ hmaps hinj

lemma card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

lemma primeCountingMod_le_div_add_one (n : ℕ) {q : ℕ} (a : ZMod q) :
    (primeCountingMod n q a : ℝ) ≤ (n : ℝ) / q + 1 := by
  refine le_trans ?_ (card_class_le_real n a)
  rw [primeCountingMod_eq]
  refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma abs_sub_le_max_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ max a b := by
  rw [abs_le]
  constructor <;> linarith [le_max_left a b, le_max_right a b]

lemma E_le_max (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ max ((n : ℝ) / q + 1) ((Nat.primeCounting n : ℝ) / q.totient) := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  exact (abs_sub_le_max_of_nonneg (Nat.cast_nonneg _) (by positivity)).trans
    (max_le_max (primeCountingMod_le_div_add_one n (u : ZMod q)) le_rfl)

lemma E_le_primeCounting (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ Nat.primeCounting n := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have hA : (primeCountingMod n q u : ℝ) ≤ Nat.primeCounting n := by
    exact_mod_cast primeCountingMod_le_primeCounting n q (u : ZMod q)
  have hφ : 1 ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega) : 1 ≤ q.totient)
  have hB : (Nat.primeCounting n : ℝ) / q.totient ≤ Nat.primeCounting n :=
    div_le_self (by positivity) hφ
  calc
    |(primeCountingMod n q u : ℝ) - (Nat.primeCounting n : ℝ) / q.totient|
        ≤ max (primeCountingMod n q u : ℝ)
          ((Nat.primeCounting n : ℝ) / q.totient) :=
      abs_sub_le_max_of_nonneg (by positivity) (by positivity)
    _ ≤ Nat.primeCounting n := max_le hA hB

/-- An elementary logarithmic lower bound for Euler's totient. -/
lemma le_totient_mul_log {n : ℕ} (h : 0 < n) :
    (n : ℝ) ≤ (n.totient : ℝ) * (2 * Real.log n + 1) := by
  have A (S : Finset ℕ) : ∀ a, (∀ p ∈ S, a < p) →
      a / (a + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) :=
    S.induction_on_min (by simp; bound) fun b S m i a h ↦ by
      obtain ⟨_, rfl⟩ := (h b (by simp)).dest
      grw [prod_insert, ← i _ m] <;> simp [field, (m _).mt] <;> nlinarith
  grw [← (pow_card_le_prod _ _ 2 _).trans (Nat.le_of_dvd h n.prod_primeFactors_dvd),
    ← Rat.cast_natCast (n.totient), Nat.totient_eq_mul_prod_factors, ← A _ 1] <;>
      simp +contextual [field, one_lt, two_le]
  nlinarith [Real.log_two_gt_d9]

lemma two_mul_primeCounting_le (n : ℕ) : 2 * Nat.primeCounting n ≤ n + 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> decide
  · have h := Nat.primeCounting_add_le (a := 2) (k := 2) (n := n - 2)
      (by norm_num) (by norm_num)
    have hπ : Nat.primeCounting 2 = 1 := by decide
    have hφ : Nat.totient 2 = 1 := by decide
    rw [show 2 + (n - 2) = n by omega, hπ, hφ] at h
    simp only [one_mul] at h
    omega

lemma primeCounting_mul_log_add_one_le_four {x : ℕ} (hx : 256 ≤ x) :
    (Nat.primeCounting x : ℝ) * (Real.log x + 1) ≤ 4 * x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hxR : (256 : ℝ) ≤ x := by exact_mod_cast hx
  have hexp : Real.exp 2 ≤ (256 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have he : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_three.le
    calc
      Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
        mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
      _ ≤ (256 : ℝ) := by norm_num
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hsqrt256 : √(256 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL5 : 5 ≤ Real.log (x : ℝ) := by
    calc
      (5 : ℝ) ≤ Real.log (256 : ℝ) := by
        rw [hlog256]
        nlinarith [Real.log_two_gt_d9]
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxR
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hSpos : 0 < √(x : ℝ) := Real.sqrt_pos.2 hx0
  have hS0 : 0 ≤ √(x : ℝ) := hSpos.le
  have hratio : Real.log (x : ℝ) / √(x : ℝ) ≤ 3 / 8 := by
    calc
      Real.log (x : ℝ) / √(x : ℝ) ≤ Real.log (256 : ℝ) / √(256 : ℝ) := by
        apply Real.log_div_sqrt_antitoneOn
        · exact hexp
        · exact hexp.trans hxR
        · exact hxR
      _ = (8 * Real.log 2) / 16 := by rw [hlog256, hsqrt256]
      _ ≤ 3 / 8 := by nlinarith [Real.log_two_lt_d9]
  have hLS : √(x : ℝ) * Real.log (x : ℝ) ≤ (3 / 8 : ℝ) * x := by
    have h := (div_le_iff₀ hSpos).mp hratio
    calc
      √(x : ℝ) * Real.log (x : ℝ) = Real.log (x : ℝ) * √(x : ℝ) := by ring
      _ ≤ ((3 / 8 : ℝ) * √(x : ℝ)) * √(x : ℝ) :=
        mul_le_mul_of_nonneg_right h hS0
      _ = (3 / 8 : ℝ) * x := by
        nlinarith [Real.sq_sqrt hx0.le]
  have hcheb := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) hx1
  rw [Nat.floor_natCast, Real.log_sqrt hx0.le] at hcheb
  have hPL : (Nat.primeCounting x : ℝ) * Real.log x ≤
      2 * Real.log 4 * x + √(x : ℝ) * Real.log x := by
    calc
      (Nat.primeCounting x : ℝ) * Real.log x ≤
          (Real.log 4 * x / (Real.log x / 2) + √(x : ℝ)) * Real.log x :=
        mul_le_mul_of_nonneg_right hcheb hLpos.le
      _ = 2 * Real.log 4 * x + √(x : ℝ) * Real.log x := by
        field_simp [hLpos.ne']
  have hP5 : 5 * (Nat.primeCounting x : ℝ) ≤
      (Nat.primeCounting x : ℝ) * Real.log x := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.primeCounting x))
      (show 0 ≤ Real.log (x : ℝ) - 5 by linarith)]
  have hlog4 : 2 * Real.log 4 ≤ 14 / 5 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h]
    nlinarith [Real.log_two_lt_d9]
  calc
    (Nat.primeCounting x : ℝ) * (Real.log x + 1) ≤
        (6 / 5 : ℝ) * ((Nat.primeCounting x : ℝ) * Real.log x) := by
      nlinarith
    _ ≤ (6 / 5 : ℝ) * (2 * Real.log 4 * x + √(x : ℝ) * Real.log x) := by
      gcongr
    _ ≤ 4 * x := by nlinarith

lemma residueTerm_le_four {n q x : ℕ} (hn : n ≤ x) (hq : 1 ≤ q)
    (hqx : q * q ≤ x) : (n : ℝ) / q + 1 ≤ 4 * (x : ℝ) / q := by
  have hqx_nat : q ≤ x := by nlinarith
  have hnR : (n : ℝ) ≤ x := by exact_mod_cast hn
  have hqR_nat : (q : ℝ) ≤ x := by exact_mod_cast hqx_nat
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnum : (n : ℝ) + q ≤ 4 * x := by nlinarith
  calc
    (n : ℝ) / q + 1 = ((n : ℝ) + q) / q := by field_simp [hq0.ne']
    _ ≤ 4 * (x : ℝ) / q := div_le_div_of_nonneg_right hnum hq0.le

lemma mainTerm_le_four_of_large {n q x : ℕ} (hn : n ≤ x) (hq : 16 ≤ q)
    (hqx : q * q ≤ x) :
    (Nat.primeCounting n : ℝ) / q.totient ≤ 4 * (x : ℝ) / q := by
  have hx256 : 256 ≤ x := by nlinarith
  have hxR : (256 : ℝ) ≤ x := by exact_mod_cast hx256
  have hqposN : 0 < q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposN
  have hφposN : 0 < q.totient := Nat.totient_pos.mpr hqposN
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast hφposN
  have hqxR : ((q : ℝ) ^ 2) ≤ x := by exact_mod_cast (show q ^ 2 ≤ x by simpa [pow_two] using hqx)
  have hlogq : 2 * Real.log q ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (sq_pos_of_pos hqpos) hqxR
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have htot := le_totient_mul_log (n := q) hqposN
  have hqtot : (q : ℝ) ≤ q.totient * (Real.log (x : ℝ) + 1) := by
    calc
      (q : ℝ) ≤ q.totient * (2 * Real.log q + 1) := htot
      _ ≤ q.totient * (Real.log (x : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hφpos.le
  have hπn : (Nat.primeCounting n : ℝ) ≤ Nat.primeCounting x := by
    exact_mod_cast Nat.monotone_primeCounting hn
  have hπx0 : (0 : ℝ) ≤ Nat.primeCounting x := Nat.cast_nonneg _
  have hπx := primeCounting_mul_log_add_one_le_four (x := x) hx256
  calc
    (Nat.primeCounting n : ℝ) / q.totient ≤ (Nat.primeCounting x : ℝ) / q.totient :=
      div_le_div_of_nonneg_right hπn hφpos.le
    _ ≤ (Nat.primeCounting x : ℝ) * (Real.log (x : ℝ) + 1) / q := by
      apply (div_le_div_iff₀ hφpos hqpos).2
      calc
        (Nat.primeCounting x : ℝ) * q ≤
            (Nat.primeCounting x : ℝ) * (q.totient * (Real.log (x : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hqtot hπx0
        _ = (Nat.primeCounting x : ℝ) * (Real.log (x : ℝ) + 1) * q.totient := by ring
    _ ≤ 4 * (x : ℝ) / q := div_le_div_of_nonneg_right hπx hqpos.le

lemma mainTerm_le_four_of_small {n q x : ℕ} (hn : n ≤ x) (hx : 16 ≤ x)
    (hq : 1 ≤ q) (hq16 : q < 16) :
    (Nat.primeCounting n : ℝ) / q.totient ≤ 4 * (x : ℝ) / q := by
  have hqposN : 0 < q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposN
  have hφposN : 0 < q.totient := Nat.totient_pos.mpr hqposN
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast hφposN
  have hqR16 : (q : ℝ) ≤ 16 := by exact_mod_cast (show q ≤ 16 by omega)
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlogq : Real.log (q : ℝ) ≤ Real.log (16 : ℝ) :=
    Real.log_le_log hqpos hqR16
  have htot := le_totient_mul_log (n := q) hqposN
  have hqtot : (q : ℝ) ≤ 7 * q.totient := by
    have hfactor : 2 * Real.log (q : ℝ) + 1 ≤ 7 := by
      rw [hlog16] at hlogq
      nlinarith [Real.log_two_lt_d9]
    calc
      (q : ℝ) ≤ q.totient * (2 * Real.log q + 1) := htot
      _ ≤ q.totient * 7 := mul_le_mul_of_nonneg_left hfactor hφpos.le
      _ = 7 * q.totient := by ring
  have hπ2 : 2 * (Nat.primeCounting n : ℝ) ≤ n + 2 := by
    exact_mod_cast two_mul_primeCounting_le n
  have hnR : (n : ℝ) ≤ x := by exact_mod_cast hn
  have hxR : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hnum : 7 * (Nat.primeCounting n : ℝ) ≤ 4 * x := by nlinarith
  calc
    (Nat.primeCounting n : ℝ) / q.totient ≤
        7 * (Nat.primeCounting n : ℝ) / q := by
      apply (div_le_div_iff₀ hφpos hqpos).2
      calc
        (Nat.primeCounting n : ℝ) * q ≤
            (Nat.primeCounting n : ℝ) * (7 * q.totient) :=
          mul_le_mul_of_nonneg_left hqtot (Nat.cast_nonneg _)
        _ = 7 * (Nat.primeCounting n : ℝ) * q.totient := by ring
    _ ≤ 4 * (x : ℝ) / q := div_le_div_of_nonneg_right hnum hqpos.le

lemma E_le_four_of_sq_le {n q x : ℕ} (hn : n ≤ x) (hqn : q ≤ n)
    (hq : 1 ≤ q) (hqx : q * q ≤ x) : E n q ≤ 4 * (x : ℝ) / q := by
  by_cases hq16 : 16 ≤ q
  · exact (E_le_max n hq).trans
      (max_le (residueTerm_le_four hn hq hqx) (mainTerm_le_four_of_large hn hq16 hqx))
  by_cases hx16 : 16 ≤ x
  · exact (E_le_max n hq).trans
      (max_le (residueTerm_le_four hn hq hqx)
        (mainTerm_le_four_of_small hn hx16 hq (by omega)))
  · refine (E_le_primeCounting n hq).trans ?_
    have hq3 : q ≤ 3 := by nlinarith
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    apply (le_div_iff₀ hqpos).2
    have hπ2 : 2 * (Nat.primeCounting n : ℝ) ≤ n + 2 := by
      exact_mod_cast two_mul_primeCounting_le n
    have hnR : (n : ℝ) ≤ x := by exact_mod_cast hn
    have hq3R : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
    have hπq : (Nat.primeCounting n : ℝ) * q ≤ 3 * Nat.primeCounting n := by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hq3R (Nat.cast_nonneg (Nat.primeCounting n))
    by_cases hx1 : x = 1
    · have hq1 : q = 1 := by nlinarith
      have hn1 : n = 1 := by omega
      subst x
      subst q
      subst n
      norm_num [Nat.primeCounting_eq_zero_iff]
    · have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
      nlinarith

/-- The exact finite supremum bound for the m7 `uniformPrimeError` definition. -/
theorem uniformPrimeError_le_four_mul_div_of_sq_le_aux (x q : ℕ) (hq : 1 ≤ q)
    (hqx : q * q ≤ x) : uniformPrimeError x q ≤ 4 * (x : ℝ) / (q : ℝ) := by
  let _ : Nonempty {t : ℕ // t ≤ x} := ⟨⟨0, Nat.zero_le x⟩⟩
  apply ciSup_le
  intro t
  have ht : (t : ℕ) ≤ x := t.property
  by_cases hqt : q ≤ t
  · exact E_le_four_of_sq_le ht hqt hq hqx
  · have htq : t < q := by omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hE : E t q ≤ (q : ℝ) := by
      calc
        E t q ≤ Nat.primeCounting t := E_le_primeCounting t hq
        _ ≤ (t : ℝ) := by exact_mod_cast primeCounting_le_self t
        _ ≤ (q : ℝ) := by exact_mod_cast (show t ≤ q by omega)
    have hqxR : (q : ℝ) * q ≤ x := by exact_mod_cast hqx
    have hqdiv : (q : ℝ) ≤ (x : ℝ) / q := (le_div_iff₀ hqpos).2 hqxR
    calc
      E t q ≤ (q : ℝ) := hE
      _ ≤ (x : ℝ) / q := hqdiv
      _ = 1 * ((x : ℝ) / q) := by ring
      _ ≤ 4 * ((x : ℝ) / q) :=
        mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (Nat.cast_nonneg _) hqpos.le)
      _ = 4 * (x : ℝ) / q := by ring

end Erdos4

/-- Direct candidate with the moving supremum written inline. -/
theorem solution (x q : ℕ) (hq : 1 ≤ q) (hqx : q * q ≤ x) :
    (⨆ t : {t : ℕ // t ≤ x}, ElliottHalberstam.E t q) ≤
      4 * (x : ℝ) / (q : ℝ) := by
  exact Erdos4.uniformPrimeError_le_four_mul_div_of_sq_le_aux x q hq hqx

#print axioms solution
