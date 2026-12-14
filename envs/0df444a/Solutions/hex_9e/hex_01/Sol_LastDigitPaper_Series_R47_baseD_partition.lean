-- Prove2me | solution 1 for LastDigitPaper.Series.R47_baseD_partition
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:57:26.597542+00:00
-- url     : https://prove2.me/submissions/2a24c6e7-7283-45fc-8b5b-fe007d0d1554

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series.R47Aux

noncomputable def emb (s : ℂ) : Nat.Primes × ℕ → ℂ :=
  fun x => LSeries.term (fun n => (Λ n : ℂ)) s ((x.1 : ℕ) ^ (x.2 + 1))

lemma pow_cpow (p k : ℕ) (s : ℂ) :
    (((p ^ k : ℕ)) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]
  push_cast; rfl

lemma emb_eq (s : ℂ) (x : Nat.Primes × ℕ) :
    emb s x = (Real.log (x.1 : ℕ) : ℂ) * (((x.1 : ℂ) ^ s)⁻¹) ^ (x.2 + 1) := by
  have hp : 0 < (x.1 : ℕ) := x.1.prop.pos
  unfold emb
  rw [LSeries.term_of_ne_zero (pow_pos hp _).ne', vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    vonMangoldt_apply_prime x.1.prop, pow_cpow, inv_pow, div_eq_mul_inv]

lemma inj (x y : Nat.Primes × ℕ) (h : (x.1 : ℕ) ^ (x.2 + 1) = (y.1 : ℕ) ^ (y.2 + 1)) : x = y := by
  have h1 : x.1 = y.1 := by
    apply Subtype.ext
    have := congrArg Nat.minFac h
    rwa [Nat.Prime.pow_minFac x.1.prop (Nat.succ_ne_zero _),
      Nat.Prime.pow_minFac y.1.prop (Nat.succ_ne_zero _)] at this
  have h2 : x.2 = y.2 := by
    rw [h1] at h
    exact Nat.succ_injective (Nat.pow_right_injective y.1.prop.two_le h)
  exact Prod.ext h1 h2

theorem summ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => zetaLocal p s) := by
  have hsum : Summable (LSeries.term (fun n => (Λ n : ℂ)) s) := LSeriesSummable_vonMangoldt hs
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) :=
    fun x y h => inj x y h
  have hsumm : Summable (emb s) := hsum.comp_injective hinj
  have h := hsumm.prod
  refine h.congr (fun p => ?_)
  unfold zetaLocal
  simp_rw [emb_eq]
  have hq : 1 < ‖(p : ℂ) ^ (s)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
    exact Real.one_lt_rpow (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hq0 : (p : ℂ) ^ s ≠ 0 := by intro h; rw [h] at hq; simp at hq; linarith
  have hr : ‖((p : ℂ) ^ s)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  simp_rw [pow_succ]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
  have : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ s = 1 := sub_eq_zero.mp h
    rw [this] at hq; simp at hq
  field_simp

theorem part {s : ℂ} (hs : 1 < s.re) (u : ℕ) :
    Summable (fun p : Nat.Primes => if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10 then zetaLocal p s else 0) :=
  Summable.of_norm_bounded (summ hs).norm (fun p => by split_ifs <;> simp)

theorem pt (p : Nat.Primes) (z : ℂ) :
    ((if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = 1 % 10 then z else 0) +
     (if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = 3 % 10 then z else 0) +
     (if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = 7 % 10 then z else 0) +
     (if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = 9 % 10 then z else 0)) =
    if 5 < (p : ℕ) then z else 0 := by
  have hp := p.2
  by_cases h5 : 5 < (p : ℕ)
  · have n2 : ¬ 2 ∣ (p : ℕ) := fun h =>
      by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
    have n5 : ¬ 5 ∣ (p : ℕ) := fun h =>
      by have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h; omega
    have : (p : ℕ) % 10 = 1 ∨ (p : ℕ) % 10 = 3 ∨ (p : ℕ) % 10 = 7 ∨ (p : ℕ) % 10 = 9 := by omega
    rcases this with h | h | h | h <;> simp [h5, h]
  · simp [h5]

theorem fin {s : ℂ} (hs : 1 < s.re) :
    baseD 1 s + baseD 3 s + baseD 7 s + baseD 9 s = D40 s := by
  have e : ∀ u, baseD u s = ∑' p : Nat.Primes,
      (if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10 then zetaLocal p s else 0) := fun u => rfl
  have h1 := part hs 1
  have h3 := part hs 3
  have h7 := part hs 7
  have h9 := part hs 9
  rw [e, e, e, e, ← h1.tsum_add h3, ← (h1.add h3).tsum_add h7,
    ← ((h1.add h3).add h7).tsum_add h9]
  unfold D40
  exact tsum_congr (fun p => pt p _)

end LastDigitPaper.Series.R47Aux

theorem solution {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.baseD 1 s + LastDigitPaper.Series.baseD 3 s + LastDigitPaper.Series.baseD 7 s + LastDigitPaper.Series.baseD 9 s = LastDigitPaper.Series.D40 s :=
  LastDigitPaper.Series.R47Aux.fin hs
