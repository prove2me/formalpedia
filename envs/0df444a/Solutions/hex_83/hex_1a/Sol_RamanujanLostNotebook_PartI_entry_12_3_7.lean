-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:28:57.060474+00:00
-- url     : https://prove2.me/submissions/07aa022e-d2f3-44f6-b1ef-0d749107a411

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_17.hex_2d.Def_RNotes_PartI_Chapter12_Entry_12_3_7
import Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_7`

Title: Sextic dissection of three quadratic q-series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.7, p. 270, eq. (12.3.15).
Follows from: `RNotes.PartI.Chapter12.Entry_12_3_7.entry_12_3_7 (q a) (h : Domain q a)`, display (12.3.15), in the namespace `RNotes.PartI.Chapter12.Entry_12_3_7` opened near the end of the file (the earlier part of the file is `RNotes.PartIII.Chapter02.Entry_2_1_2.WatsonFor1237`); `Domain q a` is `‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ (2 * k + 1))`. Note: do not use the Statements.lean definition of the same name: it writes `p :=
qPochhammerFactor`, a single factor `1 - a * q ^ n`, where the book has a finite product, so it is not the identity the entry theorem proves.
Difference: missing hypothesis: rnote `Domain` requires `q ≠ 0` and the node does not assume it, so the case `q = 0` must be handled directly; the remaining parts of `Domain` (`a ≠ -(q ^ (2 * k + 1))` for all `k : ℤ`, from `hd3`) follow from the node's nonvanishing hypotheses.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote writes `1 / a * (∑' ...)`, the node `(∑' ...) / a`; argument forms `-(a * q)`, `-(q ^ 5 / a)` versus `(-a) * q`, `(-(q ^ 5)) / a` and similar.
Difference: rnote `poch` (`RNotes.PartI.Chapter12.PF.poch`) is the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1237_poch (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q n = qPoch x Q n :=
  RNotes.finiteQPoch_eq_prod_range x Q n

private theorem entry1237_pinf (x Q : ℂ) :
    RNotes.qPochhammerInfinity x Q = qPochInf x Q := rfl

private theorem entry1237_prefix_ne_zero {x Q : ℂ}
    (h : ∀ n : ℕ, qPoch x Q (n + 1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n =>
      simpa only [entry1237_poch, Nat.succ_eq_add_one] using h n

private theorem entry1237_factor_ne_zero {x Q : ℂ}
    (hQ : ‖Q‖ < 1) (h : qPochInf x Q ≠ 0) (n : ℕ) :
    1 - x * Q ^ n ≠ 0 := by
  have hf : ∀ m : ℕ, RNotes.Upstream.finiteQPoch x Q m ≠ 0 := by
    intro m hm
    apply h
    rw [← entry1237_pinf,
      RNotes.qPochhammerInfinity_eq_finite_mul_shift x Q hQ m,
      hm, zero_mul]
  exact RNotes.qPochhammerFactor_ne_zero_of_finiteQPoch x Q hf n

private theorem entry1237_summable (q x y : ℂ) (r : ℕ)
    (hQ : ‖q ^ 6‖ < 1)
    (hd : ∀ n : ℕ, qPoch x (q ^ 6) (n + 1) *
      qPoch y (q ^ 6) (n + 1) ≠ 0) :
    Summable (fun n : ℕ => q ^ (6 * n ^ 2 + 6 * n + r) /
      (qPoch x (q ^ 6) (n + 1) * qPoch y (q ^ 6) (n + 1))) := by
  have hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x (q ^ 6) n ≠ 0 :=
    entry1237_prefix_ne_zero (fun n h => hd n (by rw [h, zero_mul]))
  have hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y (q ^ 6) n ≠ 0 :=
    entry1237_prefix_ne_zero (fun n h => hd n (by rw [h, mul_zero]))
  have hs := RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel_summable
    (1 : ℂ) x y (q ^ 6) (fun n => n ^ 2 + n)
    (fun n => n + 1) (fun n => n + 1) hQ hx hy
    (by intro n; omega)
  refine (hs.mul_left (q ^ r)).congr ?_
  intro n
  change q ^ r * RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel
    1 x y (q ^ 6) (fun m => m ^ 2 + m)
    (fun m => m + 1) (fun m => m + 1) n = _
  simp only [RNotes.PartII.Chapter07.Entry_7_2_1.quotientKernel,
    one_pow, one_mul, entry1237_poch]
  have hp : q ^ (6 * n ^ 2 + 6 * n + r) =
      q ^ r * (q ^ 6) ^ (n ^ 2 + n) := by
    rw [show 6 * n ^ 2 + 6 * n + r = 6 * (n ^ 2 + n) + r by ring,
      pow_add, pow_mul] <;> ring
  rw [hp]
  ring

private theorem entry1237_zero_sum (r : ℕ) (hr : r ≠ 0)
    (f : ℕ → ℂ) :
    (∑' n : ℕ, ((0 : ℂ) ^ (6 * n ^ 2 + 6 * n + r) / f n)) = 0 := by
  calc
    _ = (∑' _n : ℕ, (0 : ℂ)) := by
      apply tsum_congr
      intro n
      rw [zero_pow (by omega : 6 * n ^ 2 + 6 * n + r ≠ 0), zero_div]
    _ = 0 := by simp

private theorem entry1237_orbit (q a : ℂ)
    (hQ : ‖q ^ 2‖ < 1) (hq0 : q ≠ 0)
    (hA : qPochInf ((-a) * q) (q ^ 2) ≠ 0)
    (hB : qPochInf ((-q) / a) (q ^ 2) ≠ 0) :
    ∀ k : ℤ, a ≠ -(q ^ (2 * k + 1)) := by
  have hp (n : ℕ) : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
    rw [pow_succ', pow_mul]
  intro k hk
  cases k with
  | ofNat n =>
      have he : 2 * (Int.ofNat n) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by
        change 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ)
        push_cast <;> rfl
      rw [he, zpow_natCast] at hk
      apply entry1237_factor_ne_zero hQ hB n
      rw [hk, hp n]
      have hn : (q ^ 2) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 2 hq0)
      field_simp [hq0, hn] <;> ring
  | negSucc n =>
      have he : 2 * (Int.negSucc n) + 1 = -((2 * n + 1 : ℕ) : ℤ) := by
        omega
      rw [he, zpow_neg, zpow_natCast] at hk
      apply entry1237_factor_ne_zero hQ hA n
      rw [hk, neg_neg, mul_assoc, ← hp n,
        inv_mul_cancel₀ (pow_ne_zero (2 * n + 1) hq0), sub_self]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 5)) / a)) ((q ^ 6)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 6)) ((n + 1))) * (qPoch (((-a) * (q ^ 5))) ((q ^ 6)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((6 * (n ^ 2)) + (6 * n)) + 2)) / ((qPoch (((-a) * (q ^ 3))) ((q ^ 6)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 6)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((1 - (a * (∑' n : ℕ, s0 n))) - ((∑' n : ℕ, s1 n) / a)) - (∑' n : ℕ, s2 n)) = (((qPochInf ((q ^ 2)) ((q ^ 2))) ^ 2) / (((qPochInf ((q ^ 6)) ((q ^ 6))) * (qPochInf (((-a) * q)) ((q ^ 2)))) * (qPochInf (((-q) / a)) ((q ^ 2))))) := by
  intro s0 s1 s2
  have hQ6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs0 : Summable s0 :=
    entry1237_summable q ((-a) * q) (-(q ^ 5) / a) 1 hQ6 hd0
  have hs1 : Summable s1 :=
    entry1237_summable q ((-q) / a) ((-a) * q ^ 5) 1 hQ6 hd1
  have hs2 : Summable s2 :=
    entry1237_summable q ((-a) * q ^ 3) (-(q ^ 3) / a) 2 hQ6 hd2
  refine ⟨hs0, hs1, hs2, ?_⟩
  by_cases hq0 : q = 0
  · have hz0 : (∑' n : ℕ, s0 n) = 0 := by
      dsimp only [s0]
      rw [hq0]
      exact entry1237_zero_sum 1 (by decide)
        (fun n => qPoch ((-a) * 0) ((0 : ℂ) ^ 6) (n + 1) *
          qPoch (-( (0 : ℂ) ^ 5) / a) ((0 : ℂ) ^ 6) (n + 1))
    have hz1 : (∑' n : ℕ, s1 n) = 0 := by
      dsimp only [s1]
      rw [hq0]
      exact entry1237_zero_sum 1 (by decide)
        (fun n => qPoch ((-(0 : ℂ)) / a) ((0 : ℂ) ^ 6) (n + 1) *
          qPoch ((-a) * (0 : ℂ) ^ 5) ((0 : ℂ) ^ 6) (n + 1))
    have hz2 : (∑' n : ℕ, s2 n) = 0 := by
      dsimp only [s2]
      rw [hq0]
      exact entry1237_zero_sum 2 (by decide)
        (fun n => qPoch ((-a) * (0 : ℂ) ^ 3) ((0 : ℂ) ^ 6) (n + 1) *
          qPoch (-((0 : ℂ) ^ 3) / a) ((0 : ℂ) ^ 6) (n + 1))
    rw [hz0, hz1, hz2]
    simp [hq0, qPochInf]
  · have hQ2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hA : qPochInf ((-a) * q) (q ^ 2) ≠ 0 := by
      intro h
      apply hd3
      rw [h, mul_zero, zero_mul]
    have hB : qPochInf ((-q) / a) (q ^ 2) ≠ 0 := by
      intro h
      apply hd3
      rw [h, mul_zero]
    have horb := entry1237_orbit q a hQ2 hq0 hA hB
    have H := RNotes.PartI.Chapter12.Entry_12_3_7.entry_12_3_7 q a
      ⟨hq, hq0, ha, horb⟩
    have hm (x : ℂ) : 1 / a * x = x / a := by ring
    simpa only [s0, s1, s2, RNotes.PartI.Chapter12.PF.poch,
      RNotes.PartI.Chapter12.PF.pinf, entry1237_poch, entry1237_pinf,
      neg_mul, neg_div, hm] using H
