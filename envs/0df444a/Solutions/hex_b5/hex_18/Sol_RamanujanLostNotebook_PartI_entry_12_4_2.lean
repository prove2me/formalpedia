-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_4_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:11.100936+00:00
-- url     : https://prove2.me/submissions/c420fe72-88b3-4ca4-942a-e22841eb3d2a

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_a0.hex_bb.Def_RNotes_PartI_Chapter12_Entry_12_4_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_4_2`

Title: Product-weighted quadratic series and a Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.2, p. 273, eq. (12.4.3).
Follows from: `RNotes.PartI.Chapter12.Entry_12_4_2.entry_12_4_2 (q a) : RNotes.PartI.Chapter12.entry_12_4_2 q a`, display (12.4.3), statement def `RNotes.PartI.Chapter12.entry_12_4_2` (hypotheses `domain q ∧ a ≠ 0 ∧ ∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0 ∧ 1 + q ^ (2 * k + 2) / a ≠ 0`).
Difference: the rnote factor conditions follow from the node's `hd0` (the factors of the two finite products); `hd1` is extra.
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: rnote has `a ^ (-(n + 1 : ℤ))` where the node has `(1 / a) ^ (n + 1)`; argument forms `-(a * q ^ 2)`, `-(q ^ 2 / a)` versus `(-a) * (q ^ 2)`, `(-(q ^ 2)) / a`.
Difference: the rnote statement uses the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: rnote `pinf` is `qPochhammerInfinity`, the same product as platform `qPochInf` (name only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry1242_poch (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q n = qPoch x Q n :=
  RNotes.finiteQPoch_eq_prod_range x Q n

private theorem entry1242_pinf (x Q : ℂ) :
    RNotes.qPochhammerInfinity x Q = qPochInf x Q := rfl

private theorem entry1242_quadratic (q x y : ℂ) (hq : ‖q‖ < 1)
    (hQ : ‖q ^ 2‖ < 1)
    (hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x (q ^ 2) n ≠ 0)
    (hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y (q ^ 2) n ≠ 0) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
        (qPoch x (q ^ 2) n * qPoch y (q ^ 2) n)) := by
  have hxI := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch x (q ^ 2) hQ hx
  have hyI := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch y (q ^ 2) hQ hy
  have tN := RNotes.tendsto_finiteQPoch_atTop q (q ^ 2) hQ
  have tX := RNotes.tendsto_finiteQPoch_atTop x (q ^ 2) hQ
  have tY := RNotes.tendsto_finiteQPoch_atTop y (q ^ 2) hQ
  have t := tN.div (tX.mul tY) (mul_ne_zero hxI hyI)
  have hk (n : ℕ) : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ n =>
      have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
      simpa [pow_two] using h
  have hs : Summable (fun n : ℕ => q ^ (n ^ 2) *
      (qPoch q (q ^ 2) n / (qPoch x (q ^ 2) n * qPoch y (q ^ 2) n))) := by
    simpa only [Pi.div_apply, entry1242_poch] using
      RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto hq
        (k := fun n : ℕ => n ^ 2) hk t
  refine Summable.of_norm_bounded hs.norm (fun n => ?_)
  apply le_of_eq
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] <;> ring

private theorem entry1242_lambert (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (1 + q ^ (n + 1))) := by
  have hp : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hd : Tendsto (fun n : ℕ => 1 + q ^ (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hp
  have hi := hd.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hi).exists_norm_le
  have ht : Summable (fun n : ℕ => ‖RNotes.thetaNatTerm (c * q) q (n + 1)‖) :=
    ((summable_nat_add_iff 1).2 (RNotes.summable_thetaNatTerm (c * q) q hq)).norm
  have hs : Summable (fun n : ℕ =>
      RNotes.thetaNatTerm (c * q) q (n + 1) / (1 + q ^ (n + 1))) := by
    apply Summable.of_norm_bounded
      (g := fun n => C * ‖RNotes.thetaNatTerm (c * q) q (n + 1)‖) (ht.mul_left C)
    intro n
    rw [div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)
  refine hs.congr ?_
  intro n
  unfold RNotes.thetaNatTerm
  rw [mul_pow, mul_assoc, ← pow_add,
    Nat.add_comm (n + 1) (Nat.choose (n + 1) 2),
    ← RNotes.forward_triangular_eq_choose_add]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, (1 + (q ^ (n + 1))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    let s1 : ℕ → ℂ := fun n => (((((2 * ((-1 : ℂ) ^ (n + 1))) + (a ^ (n + 1))) + ((1 / a) ^ (n + 1))) * (q ^ (((n + 1) * (n + 2)) / 2))) / (1 + (q ^ (n + 1))))
    Summable s0 ∧ Summable s1 ∧
      ((((qPochInf (((-a) * q)) (q)) * (qPochInf (((-q) / a)) (q))) * (qPochInf (q) (q))) * (∑' n : ℕ, s0 n)) = (1 + (∑' n : ℕ, s1 n)) := by
  intro s0 s1
  let x : ℂ := (-a) * q ^ 2
  let y : ℂ := -(q ^ 2) / a
  have hx (n : ℕ) : RNotes.Upstream.finiteQPoch x (q ^ 2) n ≠ 0 := by
    intro he
    have he' : qPoch x (q ^ 2) n = 0 := by
      rw [← entry1242_poch, he]
    apply hd0 n
    change qPoch x (q ^ 2) n * qPoch y (q ^ 2) n = 0
    rw [he', zero_mul]
  have hy (n : ℕ) : RNotes.Upstream.finiteQPoch y (q ^ 2) n ≠ 0 := by
    intro he
    have he' : qPoch y (q ^ 2) n = 0 := by
      rw [← entry1242_poch, he]
    apply hd0 n
    change qPoch x (q ^ 2) n * qPoch y (q ^ 2) n = 0
    rw [he', mul_zero]
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs0 : Summable s0 :=
    entry1242_quadratic q x y hq hQ hx hy
  have hs1 : Summable s1 := by
    have hneg := entry1242_lambert q (-1) hq
    have hA := entry1242_lambert q a hq
    have hB := entry1242_lambert q (1 / a) hq
    refine (((hneg.mul_left (2 : ℂ)).add hA).add hB).congr ?_
    intro n
    dsimp only [s1]
    ring
  refine ⟨hs0, hs1, ?_⟩
  have hden (k : ℕ) :
      1 + a * q ^ (2 * k + 2) ≠ 0 ∧ 1 + q ^ (2 * k + 2) / a ≠ 0 := by
    have hp : q ^ (2 * k + 2) = q ^ 2 * (q ^ 2) ^ k := by
      rw [pow_add, pow_mul] <;> ring
    have eX : RNotes.qPochhammerFactor x (q ^ 2) k =
        1 + a * q ^ (2 * k + 2) := by
      dsimp [RNotes.qPochhammerFactor, x]
      rw [hp]
      ring
    have eY : RNotes.qPochhammerFactor y (q ^ 2) k =
        1 + q ^ (2 * k + 2) / a := by
      dsimp [RNotes.qPochhammerFactor, y]
      rw [hp]
      ring
    constructor
    · rw [← eX]
      exact RNotes.qPochhammerFactor_ne_zero_of_finiteQPoch x (q ^ 2) hx k
    · rw [← eY]
      exact RNotes.qPochhammerFactor_ne_zero_of_finiteQPoch y (q ^ 2) hy k
  have H := RNotes.PartI.Chapter12.Entry_12_4_2.entry_12_4_2 q a
  unfold RNotes.PartI.Chapter12.entry_12_4_2 at H
  have h := H ⟨hq, ha, hden⟩
  have hinv (n : ℕ) : a ^ (-(n + 1 : ℤ)) = (1 / a) ^ (n + 1 : ℕ) := by
    rw [zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by norm_num,
      zpow_natCast, ← inv_pow, one_div]
  simpa only [s0, s1, RNotes.PartI.Chapter12.pinf,
    entry1242_poch, entry1242_pinf, neg_mul, neg_div, hinv] using h
