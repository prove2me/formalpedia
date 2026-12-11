-- Prove2me | solution 1 for IutABC.classicalABC_of_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:09:01.7469+00:00
-- url     : https://prove2.me/submissions/9da001c2-f738-43cf-8a21-43504fa9b507

import Definitions.hex_0c.hex_f1.Def_ABC_Statements
import Mathlib
namespace IutABC
open UniqueFactorizationMonoid

lemma radZ_nonneg (a : ℤ) : 0 ≤ radical a := by
  unfold radical
  apply Finset.prod_nonneg
  intro x hx
  have h2 := normalize_normalized_factor x (mem_primeFactors.mp hx)
  simp only [id]
  exact Int.nonneg_of_normalize_eq_self h2

lemma radZ_nat (n : ℕ) : radical (n : ℤ) = ((radical n : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ m : ℕ, radical (n : ℤ) ∣ (m : ℤ) ↔ radical n ∣ m := by
    intro m
    rw [← exists_dvd_pow_iff_radical_dvd hn', ← exists_dvd_pow_iff_radical_dvd hn.ne']
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
  have h1 : radical (n : ℤ) ∣ ((radical n : ℕ) : ℤ) := (key _).2 dvd_rfl
  have h2 : radical n ∣ (radical (n:ℤ)).natAbs := (key _).1 (Int.dvd_natAbs.mpr dvd_rfl)
  have h3 : ((radical n : ℕ) : ℤ) ∣ radical (n : ℤ) := Int.natCast_dvd.mpr h2
  exact Int.dvd_antisymm (radZ_nonneg _) (by positivity) h1 h3

lemma radZ_natAbs (a : ℤ) : radical a = ((radical a.natAbs : ℕ) : ℤ) := by
  rw [← radZ_nat]; exact radical_eq_of_associated (Int.associated_natAbs a)

lemma cop_aux (a b c : ℤ) (h : IsCoprime a b) (hs : a + b + c = 0) :
    IsCoprime b c ∧ IsCoprime a c := by
  obtain ⟨u, v, huv⟩ := h
  have hc : c = -a - b := by linarith
  subst hc
  constructor
  · exact ⟨v - u, -u, by linear_combination huv⟩
  · exact ⟨u - v, -v, by linear_combination huv⟩

lemma step (C ε : ℝ)
    (hN : ∀ x y z : ℕ, 0 < x → 0 < y → Nat.Coprime x y → x + y = z →
      (z : ℝ) ≤ C * ((radical (x * y * z) : ℕ) : ℝ) ^ (1 + ε))
    (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y)
    (hz : z.natAbs = x.natAbs + y.natAbs) :
    (z.natAbs : ℝ) ≤ C * ((radical (x * y * z) : ℤ) : ℝ) ^ (1 + ε) := by
  have h := hN x.natAbs y.natAbs z.natAbs (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)
    (Int.isCoprime_iff_gcd_eq_one.mp hc) hz.symm
  have e : radical (x * y * z) = ((radical (x.natAbs * y.natAbs * z.natAbs) : ℕ) : ℤ) := by
    rw [radZ_natAbs]; simp [Int.natAbs_mul]
  rw [e]; simpa using h

theorem classicalABC_of_int' (h : ClassicalABCInt) : ClassicalABC := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun a b c ha hb hab hs => ?_⟩
  have := hC a b (-(c:ℤ)) (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
    (by simp; omega) (Nat.isCoprime_iff_coprime.mpr hab) (by push_cast [← hs]; ring)
  have hm : max |(a:ℤ)| (max |(b:ℤ)| |-(c:ℤ)|) = c := by
    subst hs; simp only [abs_neg, Nat.abs_cast]; push_cast; omega
  rw [hm] at this
  have e : radical ((a:ℤ) * b * (-(c:ℤ))) = ((radical (a*b*c) : ℕ) : ℤ) := by
    rw [mul_neg, UniqueFactorizationDomain.radical_neg]; exact_mod_cast radZ_nat (a*b*c)
  rw [e] at this
  simpa using this

theorem classicalABC_iff_int' : ClassicalABC ↔ ClassicalABCInt := by
  refine ⟨fun hN => ?_, classicalABC_of_int'⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hN ε hε
  refine ⟨C, fun a b c ha hb hc hab hs => ?_⟩
  obtain ⟨hbc, hac⟩ := cop_aux a b c hab hs
  have hm : ((max |a| (max |b| |c|) : ℤ) : ℝ) = (max a.natAbs (max b.natAbs c.natAbs) : ℕ) := by
    simp only [Int.abs_eq_natAbs]; rw [← Nat.cast_max, ← Nat.cast_max]; norm_cast
  rw [hm]
  have hcases : a.natAbs = b.natAbs + c.natAbs ∨ b.natAbs = a.natAbs + c.natAbs ∨
      c.natAbs = a.natAbs + b.natAbs := by omega
  rcases hcases with h | h | h
  · have := step C ε hC b c a hb hc hbc h
    have e : b * c * a = a * b * c := by ring
    rw [e] at this
    have : max a.natAbs (max b.natAbs c.natAbs) = a.natAbs := by omega
    rw [this]; assumption
  · have := step C ε hC a c b ha hc hac h
    have e : a * c * b = a * b * c := by ring
    rw [e] at this
    have : max a.natAbs (max b.natAbs c.natAbs) = b.natAbs := by omega
    rw [this]; assumption
  · have := step C ε hC a b c ha hb hab h
    have : max a.natAbs (max b.natAbs c.natAbs) = c.natAbs := by omega
    rw [this]; assumption

end IutABC

theorem solution (h : IutABC.ClassicalABCInt) : IutABC.ClassicalABC :=
  IutABC.classicalABC_of_int' h
