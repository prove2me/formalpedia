-- Prove2me | solution 1 for ScatPoly.Inequiv.c_eq_zero_of_b_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:55.847581+00:00
-- url     : https://prove2.me/submissions/12837ac8-9199-4219-b6d4-2af095404b26

import Mathlib
import Definitions.hex_c0.hex_56.Def_ScatPoly_Inequiv_Model
import Theorems.hex_9e.hex_0b.Thm_ScatPoly_Inequiv_slope_powersum_eq

open ScatPoly.Inequiv

private def slopePoly {F : Type*} [Field F] (q n : ℕ) (a : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range n, a i * x ^ (q ^ i - 1)

private theorem slope_quot {F : Type*} [Field F] {q n : ℕ} (hq : 1 < q)
    (a : ℕ → F) (ha : a 0 = 0) (x : F) :
    ScatPoly.Construction.qpoly q n a x / x = slopePoly q n a x := by
  unfold ScatPoly.Construction.qpoly slopePoly
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have epos : 0 < q ^ i := pow_pos (by omega) _
  by_cases hx : x = 0
  · subst x
    by_cases hi0 : i = 0
    · simp [hi0, ha]
    · have he : 1 < q ^ i := one_lt_pow₀ hq hi0
      simp [zero_pow (by omega : q ^ i - 1 ≠ 0)]
  · apply (div_eq_iff hx).2
    rw [mul_assoc, ← pow_succ, show q ^ i - 1 + 1 = q ^ i by omega]

private theorem slope_sum {F : Type*} [Field F] [Fintype F] {q n : ℕ} (hq : 1 < q)
    (hcard : Fintype.card F = q ^ n) (a : ℕ → F) :
    ∑ x : F, slopePoly q n a x = 0 := by
  classical
  unfold slopePoly
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hlt : q ^ i < q ^ n := Nat.pow_lt_pow_right hq hi'
  have hpos : 0 < q ^ i := pow_pos (by omega) _
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F _ (by rw [hcard]; omega), mul_zero]

theorem solution (F : Type*) [Field F] [Fintype F] (p r n q : ℕ) [Fact p.Prime] [CharP F p]
    (hr : 0 < r) (hq : q = p ^ r) (hn : 1 ≤ n) (hcard : Fintype.card F = q ^ n)
    (α β : ℕ → F) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hf : IsScatteredPoly q (ScatPoly.Construction.qpoly q n α)) (hg : IsScatteredPoly q (ScatPoly.Construction.qpoly q n β))
    (c d : F)
    (hset : {y : F | ∃ x : F, x ≠ 0 ∧ y = ∑ i ∈ Finset.range n, α i * x ^ (q ^ i - 1)} =
      {y : F | ∃ x : F, x ≠ 0 ∧ y = c + d * ∑ i ∈ Finset.range n, β i * x ^ (q ^ i - 1)}) :
    c = 0 := by
  classical
  have hq' : 1 < q := by rw [hq]; exact one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne'
  let Q := ScatPoly.Construction.qpoly q n (F := F)
  have addQ (a : ℕ → F) (x y : F) : Q a (x+y) = Q a x + Q a y := by
    have powers (i : ℕ) : (x+y) ^ q ^ i = x ^ q ^ i + y ^ q ^ i := by
      simpa only [iterateFrobenius_def, hq, pow_mul] using (map_add (iterateFrobenius F p (r*i)) x y)
    simp only [Q, ScatPoly.Construction.qpoly, powers, mul_add, Finset.sum_add_distrib]
  let G (x : F) := c*x + d*Q β x
  have gadd (x y : F) : G (x+y) = G x + G y := by dsimp [G]; rw [addQ]; ring
  have qα (x : F) : Q α x / x = slopePoly q n α x := slope_quot hq' α hα0 x
  have qβ (x : F) : Q β x / x = slopePoly q n β x := slope_quot hq' β hβ0 x
  have gquot (x : F) (hx : x ≠ 0) : G x / x = c + d * slopePoly q n β x := by
    rw [← qβ]; dsimp [G]; rw [add_div, mul_div_cancel_right₀ _ hx, mul_div_assoc]
  have he : {y : F | ∃ x : F, x ≠ 0 ∧ y = Q α x / x} = {y : F | ∃ x : F, x ≠ 0 ∧ y = G x / x} := by
    calc
      _ = {y : F | ∃ x : F, x ≠ 0 ∧ y = slopePoly q n α x} := by simp only [qα]
      _ = {y : F | ∃ x : F, x ≠ 0 ∧ y = c + d * slopePoly q n β x} := hset
      _ = _ := by
        apply Set.ext; intro y; constructor
        · rintro ⟨x, hx, hy⟩; exact ⟨x,hx,hy.trans (gquot x hx).symm⟩
        · rintro ⟨x, hx, hy⟩; exact ⟨x,hx,hy.trans (gquot x hx)⟩
  have sums := slope_powersum_eq F p (Q α) G (addQ α) gadd he 1 (by decide)
  simp only [pow_one, qα] at sums
  have allquot (x : F) : G x / x = c + d * slopePoly q n β x - (if x = 0 then c else 0) := by
    by_cases hx : x = 0
    · subst x; simp [← qβ]
    · rw [gquot x hx, if_neg hx, sub_zero]
  simp only [allquot, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    slope_sum hq' hcard, mul_zero, add_zero] at sums
  simp [Finset.sum_const, nsmul_eq_mul, FiniteField.cast_card_eq_zero] at sums
  first | exact sums | exact sums.symm | linear_combination sums | linear_combination -sums
