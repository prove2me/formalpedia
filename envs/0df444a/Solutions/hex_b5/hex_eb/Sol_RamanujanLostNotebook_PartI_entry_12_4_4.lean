-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:12.208862+00:00
-- url     : https://prove2.me/submissions/b0a69975-31f9-4945-aa1d-ac71918cd280

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_5b.hex_5e.Def_RNotes_PartI_Chapter12_Entry_12_4_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_4_4`

Title: Difference of two quadratic series with theta correction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.4, p. 276, eq. (12.4.14).
Follows from: `RNotes.PartI.Chapter12.Entry_12_4_4.entry_12_4_4`. `Entry_12_4_4.entry_12_4_4 (q a : ℂ)` proves the statement def `RNotes.PartI.Chapter12.entry_12_4_4 q a` ((12.4.14), with the a in the theta quotient); the three series and the right side match the node. High confidence.
Difference: Hypotheses: rnote requires `domain q ∧ a ≠ 0 ∧ (∀ k, 1 ± a q^k ≠ 0, 1 ± q^(k+1)/a ≠ 0, 1 + a^2 q^(4k+1) ≠ 0, 1 + q^(4k+3)/a^2 ≠ 0) ∧ theta (-(a^2 q^2)) (-(1/a^2)) ≠ 0`; these follow from the node's `hd0`, `hd1`, `hd2`, `hd3` (the node's `hd3` also includes the two infinite products, which are extra).
Difference: The node adds `Summable s0 ∧ Summable s1 ∧ Summable s2`; the rnote theorem is only the `tsum` equation.
Difference: rnote writes `(1/2) * ∑ ... - (1/2) * ∑ ...` where the node writes `(∑ ...)/2 - (∑ ...)/2`; `theta` (Statements.lean) uses integer (zpow) exponents `a ^ (n (n+1)/2) * b ^ (n (n-1)/2)` while platform `ramanujanTheta` uses `Int.toNat` natural powers (same values, exponents are nonnegative); rnote `phi` equals platform `thetaPhi` (name only).
Difference: rnote `poch`/`Upstream.finiteQPoch` is the recursive finite q-Pochhammer symbol and `pinf` is `qPochhammerInfinity`; platform `qPoch` is a `Finset.range` product and `qPochInf` the same infinite product (agree by `RNotes.finiteQPoch_eq_prod_range`; names only).
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry1244_poch (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q n = qPoch x Q n :=
  RNotes.finiteQPoch_eq_prod_range x Q n

private theorem entry1244_pinf (x Q : ℂ) :
    RNotes.qPochhammerInfinity x Q = qPochInf x Q := rfl

private theorem entry1244_phi (q : ℂ) :
    RNotes.PartI.Chapter12.phi q = thetaPhi q := by
  unfold RNotes.PartI.Chapter12.phi thetaPhi
  apply tsum_congr
  intro n
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun x : ℤ => x ^ 2) h
    · calc
        n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 :=
          congrArg (fun x : ℤ => x ^ 2) h
        _ = _ := neg_sq _
  rw [he, zpow_natCast]

private theorem entry1244_theta (x y : ℂ) :
    RNotes.PartI.Chapter12.theta x y = ramanujanTheta x y := by
  unfold RNotes.PartI.Chapter12.theta ramanujanTheta
  apply tsum_congr
  intro n
  change x ^ RNotes.thetaForwardInteger n * y ^ RNotes.thetaBackwardInteger n =
    x ^ RNotes.thetaForwardExponent n * y ^ RNotes.thetaBackwardExponent n
  rw [← RNotes.thetaForwardExponent_cast n, ← RNotes.thetaBackwardExponent_cast n,
    zpow_natCast, zpow_natCast]


private theorem entry1244_succ_ne (x Q : ℂ)
    (h : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q (n+1) ≠ 0) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n => exact h n

private theorem entry1244_factor_ne (x Q : ℂ)
    (h : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0) (k : ℕ) :
    1-x*Q^k ≠ 0 :=
  RNotes.qPochhammerFactor_ne_zero_of_finiteQPoch x Q h k

private theorem entry1244_square_ge (n : ℕ) : n ≤ n^2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)
    simpa [pow_two] using h

-- Nonzero finite prefixes imply nonzero infinite products on the disk.
-- Consequently both inverse prefix sequences are uniformly norm bounded.
private theorem entry1244_summable (q Q x y : ℂ)
    (hq : ‖q‖ < 1) (hQ : ‖Q‖ < 1)
    (hx : ∀ n : ℕ, RNotes.Upstream.finiteQPoch x Q n ≠ 0)
    (hy : ∀ n : ℕ, RNotes.Upstream.finiteQPoch y Q n ≠ 0)
    (e i j : ℕ → ℕ) (he : ∀ n : ℕ, n ≤ e n) :
    Summable (fun n : ℕ => q^(e n) /
      (RNotes.Upstream.finiteQPoch x Q (i n) *
        RNotes.Upstream.finiteQPoch y Q (j n))) := by
  have hxI := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch x Q hQ hx
  have hyI := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch y Q hQ hy
  obtain ⟨C,hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound x Q hQ hxI
  obtain ⟨K,hK⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound y Q hQ hyI
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C*K))
  intro n
  change ‖q^(e n) / (RNotes.Upstream.finiteQPoch x Q (i n) *
    RNotes.Upstream.finiteQPoch y Q (j n))‖ ≤ (C*K)*‖q‖^n
  calc
    _ = ‖q‖^(e n) * (‖(RNotes.Upstream.finiteQPoch x Q (i n))⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch y Q (j n))⁻¹‖) := by
      simp only [div_eq_mul_inv,mul_inv,norm_mul,norm_pow]
    _ ≤ ‖q‖^n*(C*K) :=
      mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n))
        (mul_le_mul (hC (i n)) (hK (j n)) (norm_nonneg _) hC0)
        (by positivity) (pow_nonneg (norm_nonneg q) n)
    _ = _ := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf (((-(a ^ 2)) * q)) ((q ^ 4))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((2 * n) + 1) ^ 2)) / ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((∑' n : ℕ, s0 n) / 2) - ((∑' n : ℕ, s1 n) / 2)) = ((a * (∑' n : ℕ, s2 n)) + (((qPochInf ((q ^ 4)) ((q ^ 4))) * (thetaPhi (q))) / (((a * (qPochInf (((-(a ^ 2)) * q)) ((q ^ 4)))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))))) := by
  intro s0 s1 s2
  have h0 (n : ℕ) :
      RNotes.Upstream.finiteQPoch (-a) q (n+1) *
        RNotes.Upstream.finiteQPoch (-(q/a)) q n ≠ 0 := by
    simpa only [entry1244_poch,neg_div] using hd0 n
  have h1 (n : ℕ) :
      RNotes.Upstream.finiteQPoch a q (n+1) *
        RNotes.Upstream.finiteQPoch (q/a) q n ≠ 0 := by
    simpa only [entry1244_poch] using hd1 n
  have h2 (n : ℕ) :
      RNotes.Upstream.finiteQPoch (-(a^2*q)) (q^4) (n+1) *
        RNotes.Upstream.finiteQPoch (-(q^3/a^2)) (q^4) (n+1) ≠ 0 := by
    simpa only [entry1244_poch,neg_mul,neg_div] using hd2 n
  have hx0 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-a) q n ≠ 0 :=
    entry1244_succ_ne (-a) q (fun n hz => h0 n (by rw [hz,zero_mul]))
  have hy0 (n : ℕ) : RNotes.Upstream.finiteQPoch (-(q/a)) q n ≠ 0 :=
    fun hz => h0 n (by rw [hz,mul_zero])
  have hx1 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0 :=
    entry1244_succ_ne a q (fun n hz => h1 n (by rw [hz,zero_mul]))
  have hy1 (n : ℕ) : RNotes.Upstream.finiteQPoch (q/a) q n ≠ 0 :=
    fun hz => h1 n (by rw [hz,mul_zero])
  have hx2 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(a^2*q)) (q^4) n ≠ 0 :=
    entry1244_succ_ne (-(a^2*q)) (q^4)
      (fun n hz => h2 n (by rw [hz,zero_mul]))
  have hy2 : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-(q^3/a^2)) (q^4) n ≠ 0 :=
    entry1244_succ_ne (-(q^3/a^2)) (q^4)
      (fun n hz => h2 n (by rw [hz,mul_zero]))
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs0 : Summable s0 := by
    simpa only [s0,entry1244_poch,neg_div] using
      entry1244_summable q q (-a) (-(q/a)) hq hq hx0 hy0
        (fun n => n^2) (fun n => n+1) (fun n => n) entry1244_square_ge
  have hs1 : Summable s1 := by
    simpa only [s1,entry1244_poch] using
      entry1244_summable q q a (q/a) hq hq hx1 hy1
        (fun n => n^2) (fun n => n+1) (fun n => n) entry1244_square_ge
  have hs2 : Summable s2 := by
    simpa only [s2,entry1244_poch,neg_mul,neg_div] using
      entry1244_summable q (q^4) (-(a^2*q)) (-(q^3/a^2)) hq hq4 hx2 hy2
        (fun n => (2*n+1)^2) (fun n => n+1) (fun n => n+1)
        (fun n => (show n ≤ 2*n+1 by omega).trans (entry1244_square_ge (2*n+1)))
  refine ⟨hs0,hs1,hs2,?_⟩
  have hden (k : ℕ) :
      1+a*q^k ≠ 0 ∧ 1-a*q^k ≠ 0 ∧
      1+q^(k+1)/a ≠ 0 ∧ 1-q^(k+1)/a ≠ 0 ∧
      1+a^2*q^(4*k+1) ≠ 0 ∧ 1+q^(4*k+3)/a^2 ≠ 0 := by
    have e0 : 1-(-a)*q^k = 1+a*q^k := by ring
    have e1 : 1-(-(q/a))*q^k = 1+q^(k+1)/a := by
      rw [pow_succ q k]
      ring
    have e2 : 1-(q/a)*q^k = 1-q^(k+1)/a := by
      rw [pow_succ q k]
      ring
    have hpow : (q^4)^k = q^(4*k) := (pow_mul q 4 k).symm
    have e3 : 1-(-(a^2*q))*(q^4)^k = 1+a^2*q^(4*k+1) := by
      rw [hpow,pow_add q (4*k) 1,pow_one]
      ring
    have e4 : 1-(-(q^3/a^2))*(q^4)^k = 1+q^(4*k+3)/a^2 := by
      rw [hpow,pow_add q (4*k) 3]
      ring
    refine ⟨?_,entry1244_factor_ne a q hx1 k,?_,?_,?_,?_⟩
    · simpa only [e0] using entry1244_factor_ne (-a) q hx0 k
    · simpa only [e1] using entry1244_factor_ne (-(q/a)) q hy0 k
    · simpa only [e2] using entry1244_factor_ne (q/a) q hy1 k
    · simpa only [e3] using entry1244_factor_ne (-(a^2*q)) (q^4) hx2 k
    · simpa only [e4] using entry1244_factor_ne (-(q^3/a^2)) (q^4) hy2 k
  have ht_eq :
      RNotes.PartI.Chapter12.theta (-(a^2*q^2)) (-(1/a^2)) =
        ramanujanTheta (-(a^2)*q^2) (-1/a^2) := by
    calc
      _ = ramanujanTheta (-(a^2*q^2)) (-(1/a^2)) := entry1244_theta _ _
      _ = _ := congrArg₂ ramanujanTheta (by ring) (by ring)
  have ht : RNotes.PartI.Chapter12.theta (-(a^2*q^2)) (-(1/a^2)) ≠ 0 := by
    rw [ht_eq]
    intro hz
    exact hd3 (by rw [hz,mul_zero])
  have H := RNotes.PartI.Chapter12.Entry_12_4_4.entry_12_4_4 q a
  unfold RNotes.PartI.Chapter12.entry_12_4_4 at H
  have h := H ⟨hq,ha,hden,ht⟩
  rw [ht_eq] at h
  have hhalf (z : ℂ) : (1/2)*z = z/2 := by ring
  simpa only [s0,s1,s2,RNotes.PartI.Chapter12.pinf,
    entry1244_poch,entry1244_pinf,entry1244_phi,neg_mul,neg_div,hhalf] using h
