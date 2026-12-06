-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_4_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:31.098076+00:00
-- url     : https://prove2.me/submissions/d7e2b71c-b53c-4a89-8150-bf2da34274e5

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_5d.hex_3b.Def_RNotes_PartI_Chapter12_Entry_12_4_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_4_3`

Title: Quartic series plus an odd-pole series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.3, p. 274, eq. (12.4.6).
Follows from: `RNotes.PartI.Chapter12.Entry_12_4_3.entry_12_4_3`. `Entry_12_4_3.entry_12_4_3 (q a : ℂ)` proves the statement def `RNotes.PartI.Chapter12.entry_12_4_3 q a` (Statements.lean, (12.4.6)); both series, the (1 + 1/a) factor and the infinite-product quotient with psi q match the node term by term. High confidence.
Difference: The rnote statement is a `tsum` equation under `domain q ∧ a ≠ 0 ∧ ∀ k, 1 + a q^(4k) ≠ 0 ∧ 1 + q^(4k+4)/a ≠ 0 ∧ 1 - a q^(2k+1) ≠ 0 ∧ 1 - q^(2k+1)/a ≠ 0`; these follow from the node's `hd0`, `hd1`; `hd2` (nonvanishing of the infinite-product denominator) is extra in the node.
Difference: The node adds `Summable s0 ∧ Summable s1`; the rnote theorem is only the equation, so summability must be proved separately.
Difference: Argument forms differ: rnote `-(a * q ^ 2)`, `-(q ^ 2 / a)`, `-(q ^ 4 / a)` versus the node's `(-a) * (q ^ 2)`, `(-(q ^ 2)) / a`, `(-(q ^ 4)) / a`; `psi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2)` is the platform `thetaPsi` (name only).
Difference: rnote `poch`/`Upstream.finiteQPoch` is the recursive finite q-Pochhammer symbol and `pinf` is `qPochhammerInfinity`; platform `qPoch` is a `Finset.range` product and `qPochInf` the same infinite product (agree by `RNotes.finiteQPoch_eq_prod_range`; names only).
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open scoped BigOperators

noncomputable section

private lemma c1243_finite (z Q : ℂ) (n : ℕ) :
    qPoch z Q n = Upstream.finiteQPoch z Q n :=
  (finiteQPoch_eq_prod_range z Q n).symm

private lemma c1243_infinite (z Q : ℂ) :
    qPochInf z Q = qPochhammerInfinity z Q := rfl

private lemma c1243_psi (q : ℂ) :
    thetaPsi q = RNotes.PartI.Chapter12.psi q := rfl

-- A nonzero limiting product cannot have a zero factor in any finite prefix.
private lemma c1243_factor_ne (z Q : ℂ) (hQ : ‖Q‖ < 1)
    (h : qPochhammerInfinity z Q ≠ 0) (k : ℕ) :
    1 - z * Q^k ≠ 0 := by
  intro hz
  apply h
  rw [qPochhammerInfinity_eq_finite_mul_shift z Q hQ (k+1),
    Upstream.finiteQPoch_succ, hz, mul_zero, zero_mul]

-- Uniformly bounded numerators and inverse denominators, with a
-- monomial weight whose exponent is at least its summation index.
private lemma c1243_summable (q : ℂ) (hq : ‖q‖ < 1)
    (U V W : ℕ → ℂ) (e : ℕ → ℕ) (he : ∀ n, n ≤ e n)
    (hU : ∃ A : ℝ, ∀ n, ‖U n‖ ≤ A)
    (hV : ∃ B : ℝ, ∀ n, ‖(V n)⁻¹‖ ≤ B)
    (hW : ∃ C : ℝ, ∀ n, ‖(W n)⁻¹‖ ≤ C) :
    Summable (fun n : ℕ => U n * q^(e n) / (V n * W n)) := by
  obtain ⟨A,hA⟩ := hU
  obtain ⟨B,hB⟩ := hV
  obtain ⟨C,hC⟩ := hW
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
    (A*B*C)).of_norm_bounded
  intro n
  change ‖U n * q^(e n) / (V n * W n)‖ ≤ (A*B*C)*‖q‖^n
  have hp : ‖q^(e n)‖ ≤ ‖q‖^n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  calc
    _ = ‖U n‖ * ‖q^(e n)‖ * ‖(V n)⁻¹‖ * ‖(W n)⁻¹‖ := by
      simp only [div_eq_mul_inv, mul_inv, norm_mul] <;> ring
    _ ≤ (A*‖q‖^n)*B*C :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul (hA n) hp (norm_nonneg _) hA0)
          (hB n) (norm_nonneg _) (by positivity))
        (hC n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma c1243_exp_ge (n : ℕ) : n ≤ 2*n^2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h : n+1 ≤ (n+1)*(n+1) := by
      simpa only [mul_one] using
        Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)
    change n+1 ≤ 2*((n+1)^2)
    rw [pow_two]
    omega

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open scoped BigOperators
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch ((q ^ 2)) ((q ^ 4)) (n))) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n))))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) + ((1 + (1 / a)) * (∑' n : ℕ, s1 n))) = ((((qPochInf (((-a) * (q ^ 2))) ((q ^ 4))) * (qPochInf (((-(q ^ 2)) / a)) ((q ^ 4)))) * (thetaPsi (q))) / (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2))))) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hn4 : (-(q^4))/a = -(q^4/a) := by ring
  have hn2 : (-(q^2))/a = -(q^2/a) := by ring
  have hna : (-a)*(q^2) = -(a*q^2) := by ring
  simp only [c1243_infinite,hn4] at hd2
  have hA : qPochhammerInfinity (-a) (q^4) ≠ 0 := by
    intro hz
    exact hd2 (by simp [hz])
  have hB : qPochhammerInfinity (-(q^4/a)) (q^4) ≠ 0 := by
    intro hz
    exact hd2 (by simp [hz])
  have hC : qPochhammerInfinity (a*q) (q^2) ≠ 0 := by
    intro hz
    exact hd2 (by simp [hz])
  have hD : qPochhammerInfinity (q/a) (q^2) ≠ 0 := by
    intro hz
    exact hd2 (by simp [hz])
  have hden (k : ℕ) :
      1+a*q^(4*k) ≠ 0 ∧
      1+q^(4*k+4)/a ≠ 0 ∧
      1-a*q^(2*k+1) ≠ 0 ∧
      1-q^(2*k+1)/a ≠ 0 := by
    have ha' := c1243_factor_ne (-a) (q^4) hq4 hA k
    have hb' := c1243_factor_ne (-(q^4/a)) (q^4) hq4 hB k
    have hc' := c1243_factor_ne (a*q) (q^2) hq2 hC k
    have hd' := c1243_factor_ne (q/a) (q^2) hq2 hD k
    rw [show 1-(-a)*(q^4)^k = 1+a*q^(4*k) by
      rw [← pow_mul] <;> ring] at ha'
    rw [show 1-(-(q^4/a))*(q^4)^k = 1+q^(4*k+4)/a by
      rw [← pow_mul,pow_add q (4*k) 4] <;> ring] at hb'
    rw [show 1-(a*q)*(q^2)^k = 1-a*q^(2*k+1) by
      rw [← pow_mul,pow_add q (2*k) 1,pow_one] <;> ring] at hc'
    rw [show 1-(q/a)*(q^2)^k = 1-q^(2*k+1)/a by
      rw [← pow_mul,pow_add q (2*k) 1,pow_one] <;> ring] at hd'
    exact ⟨ha',hb',hc',hd'⟩
  have hmain := RNotes.PartI.Chapter12.Entry_12_4_3.entry_12_4_3 q a
  unfold RNotes.PartI.Chapter12.entry_12_4_3 at hmain
  have heq := hmain ⟨hq,ha,hden⟩
  obtain ⟨A,hAn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (q^2) (q^4) hq4
  obtain ⟨B,hBn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a) (q^4) hq4 hA
  obtain ⟨C,hCn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q^4/a)) (q^4) hq4 hB
  obtain ⟨D,hDn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  obtain ⟨E,hEn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a*q) (q^2) hq2 hC
  obtain ⟨F,hFn⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q/a) (q^2) hq2 hD
  dsimp only
  simp only [c1243_finite,c1243_infinite,c1243_psi,hn4,hn2,hna]
  refine ⟨?_,?_,?_⟩
  · exact c1243_summable q hq
      (fun n => (-1:ℂ)^n * Upstream.finiteQPoch (q^2) (q^4) n)
      (fun n => Upstream.finiteQPoch (-a) (q^4) (n+1))
      (fun n => Upstream.finiteQPoch (-(q^4/a)) (q^4) n)
      (fun n => 2*n^2) c1243_exp_ge
      ⟨A,fun n => by
        change ‖(-1:ℂ)^n * Upstream.finiteQPoch (q^2) (q^4) n‖ ≤ A
        simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        exact hAn n⟩
      ⟨B,fun n => hBn (n+1)⟩ ⟨C,hCn⟩
  · exact c1243_summable q hq
      (fun n => Upstream.finiteQPoch (-q) q (2*n))
      (fun n => Upstream.finiteQPoch (a*q) (q^2) (n+1))
      (fun n => Upstream.finiteQPoch (q/a) (q^2) (n+1))
      (fun n => n+1) (fun n => by omega)
      ⟨D,fun n => hDn (2*n)⟩ ⟨E,fun n => hEn (n+1)⟩ ⟨F,fun n => hFn (n+1)⟩
  · exact heq
