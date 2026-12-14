-- Prove2me | solution 1 for LastDigitPaper.Series.R46_refuted
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:49:28.21414+00:00
-- url     : https://prove2.me/submissions/48ffbe9d-b418-467e-ba48-4933eb0f3b9d

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

namespace R46Aux
open LastDigitPaper.Series

theorem pp_inj : Function.Injective
    (fun c : (Σ _ : Nat.Primes, ℕ) => (c.1 : ℕ) ^ (c.2 + 1)) := by
  rintro ⟨⟨p, hp⟩, k⟩ ⟨⟨q, hq⟩, l⟩ h
  simp only at h
  have hpq : p = q := by
    have : p ∣ q ^ (l + 1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow this)
  subst hpq
  have : k + 1 = l + 1 := Nat.pow_right_injective hp.two_le h
  have : k = l := by omega
  subst this
  rfl

theorem term_pp (s : ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.term (fun n => (Λ n : ℂ)) s ((p : ℕ) ^ (k + 1)) =
      (Real.log p : ℂ) * (((p : ℂ) ^ s)⁻¹) ^ (k + 1) := by
  have hp0 : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ p.2.ne_zero
  rw [LSeries.term_of_ne_zero hp0]
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.2]
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, inv_pow, div_eq_mul_inv]

theorem local_eq (s : ℂ) (hs : 1 < s.re) (p : Nat.Primes) :
    ∑' k : ℕ, LSeries.term (fun n => (Λ n : ℂ)) s ((p : ℕ) ^ (k + 1)) = zetaLocal p s := by
  simp only [term_pp]
  have hq : ‖((p : ℂ) ^ s)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast_cpow_of_pos p.2.pos]
    apply inv_lt_one_of_one_lt₀
    exact Real.one_lt_rpow (by exact_mod_cast p.2.one_lt) (by linarith)
  have hne : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ s = 1 := sub_eq_zero.1 h
    have h2 : ‖((p : ℂ) ^ s)⁻¹‖ = 1 := by rw [this]; simp
    linarith
  rw [tsum_mul_left]
  have := tsum_geometric_of_norm_lt_one hq
  have h3 : ∑' k : ℕ, (((p : ℂ) ^ s)⁻¹) ^ (k + 1) =
      ((p : ℂ) ^ s)⁻¹ * (1 - ((p : ℂ) ^ s)⁻¹)⁻¹ := by
    simp_rw [pow_succ, tsum_mul_right, this]
    exact mul_comm _ _
  rw [h3]
  have hz : (p : ℂ) ^ s ≠ 0 := by
    have := Complex.norm_natCast_cpow_pos_of_pos p.2.pos s
    intro h; rw [h] at this; simp at this
  unfold zetaLocal
  field_simp

theorem summable_local (s : ℂ) (hs : 1 < s.re) : Summable (fun p : Nat.Primes => zetaLocal p s) := by
  have hsum : Summable (LSeries.term (fun n => (Λ n : ℂ)) s) := LSeriesSummable_vonMangoldt hs
  have h2 : Summable (fun c : (Σ _ : Nat.Primes, ℕ) =>
      LSeries.term (fun n => (Λ n : ℂ)) s ((c.1 : ℕ) ^ (c.2 + 1))) := hsum.comp_injective pp_inj
  have := h2.sigma
  refine this.congr (fun p => ?_)
  exact local_eq s hs p

theorem DAll_LS {s : ℂ} (hs : 1 < s.re) :
    DAll s = LSeries (fun n => (Λ n : ℂ)) s := by
  have hsum : Summable (LSeries.term (fun n => (Λ n : ℂ)) s) := LSeriesSummable_vonMangoldt hs
  have hsupp : Function.support (LSeries.term (fun n => (Λ n : ℂ)) s) ⊆
      Set.range (fun c : (Σ _ : Nat.Primes, ℕ) => (c.1 : ℕ) ^ (c.2 + 1)) := by
    intro n hn
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨⟨⟨p, hp⟩, j⟩, rfl⟩
    · exfalso; apply hn
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      · rw [LSeries.term_of_ne_zero h0, vonMangoldt_eq_zero_iff.2 hpp]; simp
  have h1 : ∑' n, LSeries.term (fun n => (Λ n : ℂ)) s n =
      ∑' c : (Σ _ : Nat.Primes, ℕ), LSeries.term (fun n => (Λ n : ℂ)) s ((c.1 : ℕ) ^ (c.2 + 1)) :=
    (pp_inj.tsum_eq hsupp).symm
  have hsum2 : Summable (fun c : (Σ _ : Nat.Primes, ℕ) =>
      LSeries.term (fun n => (Λ n : ℂ)) s ((c.1 : ℕ) ^ (c.2 + 1))) := hsum.comp_injective pp_inj
  rw [LSeries, h1, hsum2.tsum_sigma]
  unfold DAll
  exact (tsum_congr (fun p => local_eq s hs p)).symm

theorem tsum_excl (S : Finset Nat.Primes) (f : Nat.Primes → ℂ) (hf : Summable f) :
    ∑' p : Nat.Primes, (if p ∈ S then 0 else f p) = ∑' p, f p - ∑ p ∈ S, f p := by
  have h1 : ∑' p : Nat.Primes, (if p ∈ S then f p else 0) = ∑ p ∈ S, f p := by
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl (fun p hp => by simp [hp])
    · intro p hp; simp [hp]
  have hs2 : Summable (fun p : Nat.Primes => if p ∈ S then f p else 0) :=
    summable_of_ne_finset_zero (s := S) (fun p hp => by simp [hp])
  have : (fun p : Nat.Primes => if p ∈ S then (0:ℂ) else f p) =
      fun p => f p - (if p ∈ S then f p else 0) := by
    funext p; split_ifs <;> simp
  rw [this, hf.tsum_sub hs2, h1]

def p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
def p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
def p5 : Nat.Primes := ⟨5, Nat.prime_five⟩

theorem eq_iff (p : Nat.Primes) (a : ℕ) (ha : a.Prime) : p = ⟨a, ha⟩ ↔ (p : ℕ) = a :=
  ⟨fun h => by rw [h], fun h => Subtype.ext h⟩

theorem mem25 (p : Nat.Primes) : p ∈ ({p2, p5} : Finset Nat.Primes) ↔ ((p : ℕ) = 2 ∨ (p : ℕ) = 5) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  simp only [p2, p5, eq_iff]

theorem mem235 (p : Nat.Primes) :
    p ∈ ({p2, p3, p5} : Finset Nat.Primes) ↔ ((p : ℕ) = 2 ∨ (p : ℕ) = 3 ∨ (p : ℕ) = 5) := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  simp only [p2, p3, p5, eq_iff]

theorem ne23 : p2 ≠ p3 := fun h => by have := congrArg Subtype.val h; simp [p2, p3] at this
theorem ne25 : p2 ≠ p5 := fun h => by have := congrArg Subtype.val h; simp [p2, p5] at this
theorem ne35 : p3 ≠ p5 := fun h => by have := congrArg Subtype.val h; simp [p3, p5] at this

theorem D10_eq {s : ℂ} (hs : 1 < s.re) :
    D10 s = DAll s - zetaLocal p2 s - zetaLocal p5 s := by
  have h := tsum_excl {p2, p5} (fun p => zetaLocal p s) (summable_local s hs)
  have e : D10 s = ∑' p : Nat.Primes, (if p ∈ ({p2, p5} : Finset Nat.Primes) then 0 else zetaLocal p s) := by
    unfold D10 zetaLocal
    refine tsum_congr (fun p => ?_)
    simp only [mem25]
  rw [e, h]
  unfold DAll
  rw [Finset.sum_pair ne25]
  ring

theorem D40_eq {s : ℂ} (hs : 1 < s.re) :
    D40 s = DAll s - zetaLocal p2 s - zetaLocal p3 s - zetaLocal p5 s := by
  have h := tsum_excl {p2, p3, p5} (fun p => zetaLocal p s) (summable_local s hs)
  have e : D40 s = ∑' p : Nat.Primes, (if p ∈ ({p2, p3, p5} : Finset Nat.Primes) then 0 else zetaLocal p s) := by
    unfold D40
    refine tsum_congr (fun p => ?_)
    have h4 : (p : ℕ) ≠ 4 := by
      intro h4; have := p.2; rw [h4] at this; norm_num at this
    have hmem := mem235 p
    by_cases h5 : 5 < (p : ℕ)
    · rw [if_pos h5, if_neg (by rw [hmem]; omega)]
    · rw [if_neg h5, if_pos (by rw [hmem]; have := p.2.two_le; omega)]
  rw [e, h]
  unfold DAll
  rw [Finset.sum_insert (by simp [ne23, ne25]), Finset.sum_pair ne35]
  ring

end R46Aux

theorem R46Aux.corr {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.D40 s = - deriv riemannZeta s / riemannZeta s -
      (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) -
      (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) -
      (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) := by
  rw [R46Aux.D40_eq hs, show LastDigitPaper.Series.DAll s = - deriv riemannZeta s / riemannZeta s from
    (by rw [R46Aux.DAll_LS hs]; exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)]
  rfl

theorem solution : ¬ LastDigitPaper.Series.R46_statement := by
  intro h
  have h1 := h (s := 2) (by norm_num)
  have h2 := R46Aux.corr (s := 2) (by norm_num)
  rw [h1] at h2
  have h3 : (Real.log 3 : ℂ) / ((3 : ℂ) ^ (2:ℂ) - 1) = 0 := by linear_combination h2
  have h4 : (3 : ℂ) ^ (2:ℂ) = 9 := by
    rw [show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  rw [h4] at h3
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : (Real.log 3 : ℂ) = 0 := by
    have : (9 : ℂ) - 1 ≠ 0 := by norm_num
    exact (div_eq_zero_iff.1 h3).resolve_right this
  exact hl.ne' (by exact_mod_cast this)
