-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:39:44.297763+00:00
-- url     : https://prove2.me/submissions/98b20925-8541-46ec-b5e9-d2a5f61e9e42

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Theorems.hex_92.hex_d7.Thm_RamanujanLostNotebook_PartI_entry_9_4_2
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_7`

Title: Geometric numerator and pentagonal false theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.7, p. 235, eq. (9.4.14).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartII.Chapter01
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ n)) / (qPoch (-(q ^ 2)) (q ^ 2) n))) ∧
    Summable (ch09GTerm q 1) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ n)) / (qPoch (-(q ^ 2)) (q ^ 2) n))) = (ch09G q 1) := by
  let P : ℂ → ℂ → ℕ → ℂ := RNotes.Upstream.finiteQPoch
  have hp (a r : ℂ) (n : ℕ) : qPoch a r n = P a r n :=
    (RNotes.finiteQPoch_eq_prod_range a r n).symm
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hB : ‖-(q^2)‖ < 1 := by simpa only [norm_neg] using hQ
  have hb : RogersFine.DenominatorAdmissible (-(q^2)) (q^2) :=
    fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ hB hQ n
  have hdom : RogersFine.sourceDomain (q^2) (-q) :=
    ⟨hQ, by simpa only [norm_neg] using hq⟩
  have hc : 1+q ≠ 0 := by
    intro h
    have he : q = -1 := by linear_combination h
    rw [he, norm_neg, norm_one] at hq
    exact (lt_irrefl _ hq)
  let f : ℕ → ℂ := fun n => (-1 : ℂ)^n*q^(n*(n+1)/2)/P (-q) q n
  let t : ℕ → ℂ := fun n => q^(n*(2*n+1))/P (-q) q (2*n+1)
  have hprod (n : ℕ) : P (-q) q (2*n+1) =
      (1+q)*(P (-(q^2)) (q^2) n * P (-(q^3)) (q^2) n) := by
    induction n with
    | zero => simp [P, RNotes.Upstream.finiteQPoch_succ]
    | succ n ih =>
      have hi : 2*(n+1)+1 = (2*n+1)+1+1 := by omega
      change RNotes.Upstream.finiteQPoch (-q) q (2*(n+1)+1) = _
      rw [hi, RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ]
      change P (-q) q (2*n+1) * (1-(-q)*q^(2*n+1)) *
        (1-(-q)*q^(2*n+1+1)) = _
      rw [ih]
      simp only [P, RNotes.Upstream.finiteQPoch_succ, ← pow_mul]
      rw [pow_succ q (2*n), pow_succ q (2*n+1)]
      ring
  have hl (n : ℕ) : RogersFine.leftTerm 0 (-(q^2)) (q^2) (-q) n =
      (-1 : ℂ)^n*q^n/P (-(q^2)) (q^2) n := by
    rw [RogersFine.leftTerm, Entry_1_3_2.finiteQPoch_zero_parameter, neg_pow]
    simp [P]
    rw [div_eq_mul_inv, mul_comm]
  have hr (n : ℕ) : RogersFine.rightTerm 0 (-(q^2)) (q^2) (-q) n =
      (1+q)*t n := by
    have haff (m : ℕ) : Entry_1_6_1.affinePochhammer (-(q^2))
        (0 * (-q) * q^2) (q^2) m = (-(q^2))^m := by
      induction m with
      | zero => simp [Entry_1_6_1.affinePochhammer]
      | succ m ih =>
        rw [Entry_1_6_1.affinePochhammer_succ, ih, pow_succ]
        ring
    rw [RogersFine.rightTerm, RogersFine.coreTerm, RogersFine.coreNumerator,
      RogersFine.coreDenominator, RogersFine.homogeneousPochhammer,
      haff]
    -- Normalize the affine product directly for this parameter.
    all_goals try simp only [zero_mul, mul_zero]
    unfold t
    rw [hprod]
    simp only [P, Entry_1_3_2.finiteQPoch_zero_parameter]
    have hex : 2*n+n+2*(n*(n-1)) = n*(2*n+1) := by
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    have hpow : (-(q^2))^n * (-q)^n * (q^2)^(n*(n-1)) =
        q^(n*(2*n+1)) := by
      rw [← mul_pow, show -(q^2)*(-q) = q^3 by ring,
        ← pow_mul q 3 n, ← pow_mul q 2 (n*(n-1)), ← pow_add]
      have he : 3*n+2*(n*(n-1)) = n*(2*n+1) := by
        calc
          _ = 2*n+n+2*(n*(n-1)) := by ring
          _ = _ := hex
      rw [he]
    rw [show -q*q^2 = -(q^3) by ring]
    field_simp [hc, hb n,
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(q^3)) (q^2)
        (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hQ n]
    <;> linear_combination hpow
  obtain ⟨hs, hg, heq⟩ := entry_9_4_2 q hq
  have hf : Summable f := by simpa only [f, ← hp] using hs
  have hpair (n : ℕ) : f (2*n)+f (2*n+1) = t n := by
    have htri : (2*n)*(2*n+1)/2 = n*(2*n+1) := by
      rw [show (2*n)*(2*n+1) = (n*(2*n+1))*2 by ring]; omega
    have htri' : (2*n+1)*(2*n+1+1)/2 = n*(2*n+1)+(2*n+1) := by
      rw [show (2*n+1)*(2*n+1+1) = (n*(2*n+1)+(2*n+1))*2 by ring]; omega
    have hsign : (-1 : ℂ)^(2*n) = 1 := by rw [pow_mul]; norm_num
    have hn (k : ℕ) : P (-q) q k ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ _ (by simpa only [norm_neg] using hq) hq k
    have hrec : P (-q) q (2*n+1) = P (-q) q (2*n)*(1+q^(2*n+1)) := by
      simp only [P, RNotes.Upstream.finiteQPoch_succ, pow_succ q (2*n)]
      ring
    have hfac : 1+q^(2*n+1) ≠ 0 := by
      intro hz
      apply hn (2*n+1)
      rw [hrec, hz, mul_zero]
    dsimp [f,t]
    rw [htri,htri',pow_add q, pow_succ (-1 : ℂ) (2*n),hsign,hrec]
    field_simp [hn (2*n), hfac]
    <;> ring
  have hev : Summable (fun n : ℕ => f (2*n)) :=
    hf.comp_injective (fun x y hxy => by omega)
  have hod : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.comp_injective (fun x y hxy => by omega)
  have ht : (∑' n, t n) = ch09G q 1 := by
    simp only [hp] at heq
    rw [← heq]
    change (∑' n, t n) = ∑' n, f n
    rw [tsum_congr (fun n => (hpair n).symm), hev.tsum_add hod, tsum_even_add_odd hev hod]
  have hRF := RogersFine.identity 0 (-(q^2)) (q^2) (-q) hdom hb
  rw [RogersFine.statement, RogersFine.leftSeries, RogersFine.rightSeries,
    tsum_congr hl, tsum_congr hr, tsum_mul_left, ht] at hRF
  have hL := (RogersFine.leftTerm_summable 0 (-(q^2)) (q^2) (-q) hdom hb).congr hl
  simp only [hp]
  refine ⟨hL, hg, ?_⟩
  apply mul_left_cancel₀ hc
  simpa only [sub_neg_eq_add] using hRF
