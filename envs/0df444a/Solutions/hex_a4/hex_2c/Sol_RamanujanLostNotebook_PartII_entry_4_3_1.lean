-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:42.229524+00:00
-- url     : https://prove2.me/submissions/f8f059f9-f5c2-4b00-b502-15467c98bdc8

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_1`

Title: First Bailey specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.1, p. 89.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_1.identity`. rnote proves, for ‖q‖<1 and (a q^2;q^2)_n nonzero for all n (this is `correctedDomain`, the same as the node's hregular since 1 - a q^(2k+2) <> 0), the cleared identity (a q^2;q)_inf * leftSeries a b q = correctedRightSeries a b q for ALL complex b, where leftSeries uses H a b q n = prod_{k<n}(b + a q^(k+1)) (= node's ch04ScaledPoch b (-a q) q n) and the right summand has the
very-well-poised polynomial continuation of the (aq;q^2)_n (1 - a q^(4n+1)) factor and the tail (-b q^(2n+1);q)_inf. Multiplying by (1 - aq) turns this into the node: (1-aq)(aq^2;q)_inf = (aq;q)_inf and (1-aq) * vwpContinuation (aq) (q^2) n = (aq;q^2)_n (1 - a q^(4n+1)). The identity is on exactly the node's domain; what is not in rnote as a named theorem is the Summable conjunct of the left series and summability of the right series.
Difference: rnote's prefactor is (a q^2;q)_inf and its right summand is the node's summand divided by (1 - aq) (through the continuation `vwpContinuation (a*q) (q^2) n`); the node uses prefactor (aq;q)_inf and the explicit (aq;q^2)_n (1 - a q^(4n+1)). Equivalent after multiplying by 1 - aq (valid for every a, including aq = 1).
Difference: Node asks for Summable/HasSum while rnote states equality of tsums; summability of the series is not exported as a standalone theorem for this entry (the majorant bounds are used inside the continuity proofs only), so it would have to be re-proved.
Difference: rnote uses RNotesQseries.triangular n for n(n+1)/2 and Entry_1_3_2.scaledFinitePoch for the node's ch04ScaledPoch (same finite product).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq : ∀ (x y : ℂ),
    qPochInf x y = RNotes.qPochhammerInfinity x y := by
  intro x y
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- The node's homogeneous product is rnote's `H`. -/
private lemma ch04ScaledPoch_eq_H (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (-a * q) q n =
      RNotes.PartII.Chapter04.Entry_4_3_1.H a b q n := by
  simp only [ch04ScaledPoch, RNotes.PartII.Chapter04.Entry_4_3_1.H,
    RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch]
  apply Finset.prod_congr rfl
  intro k hk
  ring

/-- The node's `(aq;q^2)_n (1 - a q^(4n+1))` factor is `(1-aq)` times the
very-well-poised polynomial continuation, for every `a` (including `aq = 1`). -/
private lemma vwp_key (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch (a * q) (q ^ 2) n * (1 - a * q ^ (4 * n + 1)) =
      (1 - a * q) *
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation (a * q) (q ^ 2) n := by
  by_cases h : 1 - a * q = 0
  · have haq : a * q = 1 := by linear_combination -h
    have harg : a * q ^ (4 * n + 1) = q ^ (4 * n) := by
      rw [pow_succ, show a * (q ^ (4 * n) * q) = (a * q) * q ^ (4 * n) by ring,
        haq, one_mul]
    rw [harg, h, zero_mul, haq]
    cases n with
    | zero => simp
    | succ m =>
        have hz : qPoch 1 (q ^ 2) (m + 1) = 0 := by
          rw [qPoch_eq_finite, RNotes.finiteQPoch_eq_prod_range]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
        rw [hz, zero_mul]
  · rw [RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation_eq_standard
        (a * q) (q ^ 2) h n]
    rw [qPoch_eq_finite]
    have harg : (a * q) * (q ^ 2) ^ (2 * n) = a * q ^ (4 * n + 1) := by
      rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring, pow_succ]
      ring
    rw [harg]
    field_simp [h]

/-- `(aq;q)_∞ = (1-aq) (a q^2;q)_∞`. -/
private lemma prefactor_key (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (a * q) q = (1 - a * q) * qPochInf (a * q ^ 2) q := by
  rw [qPochInf_eq, qPochInf_eq]
  rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq 1]
  rw [RNotes.finiteQPoch_eq_prod_range]
  simp only [Finset.prod_range_one, pow_zero, mul_one, pow_one]
  rw [show a * q * q = a * q ^ 2 by ring]

end
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 - a * q ^ (2 * k + 2) ≠ 0) :
    Summable (fun n : ℕ =>
      ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n * ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) * a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q / qPoch (q ^ 2) (q ^ 2) n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n))) := by
  have hq2 : ‖q ^ 2‖ < 1 := RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hdom : RNotes.PartII.Chapter04.Entry_4_3_1.correctedDomain a b q := by
    refine ⟨hq, ?_⟩
    intro n
    rw [RNotes.finiteQPoch_eq_prod_range]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have harg : (a * q ^ 2) * (q ^ 2) ^ k = a * q ^ (2 * k + 2) := by
      rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * k = 2 * k + 2 by omega]
    rw [harg]
    exact hregular k
  have hident := RNotes.PartII.Chapter04.Entry_4_3_1.identity a b q hdom
  have hch : ∀ n, ch04ScaledPoch b (-a * q) q n =
      RNotes.PartII.Chapter04.Entry_4_3_1.H a b q n := ch04ScaledPoch_eq_H a b q
  have hL_eq : (fun n : ℕ => ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) =
      fun n => RNotes.PartII.Chapter04.Entry_4_3_1.leftTerm a b q n := by
    funext n
    rw [hch n]
    simp only [RNotes.PartII.Chapter04.Entry_4_3_1.leftTerm, qPoch_eq_finite]
    rfl
  have hR_eq : (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n *
      ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) *
      a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q /
      qPoch (q ^ 2) (q ^ 2) n) =
      fun n => (1 - a * q) *
        RNotes.PartII.Chapter04.Entry_4_3_1.correctedRightTerm a b q n := by
    funext n
    rw [hch (2 * n)]
    simp only [RNotes.PartII.Chapter04.Entry_4_3_1.correctedRightTerm,
      RNotes.PartII.Chapter04.Entry_4_3_1.rightTail,
      RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent,
      qPoch_eq_finite, qPochInf_eq]
    have hv := vwp_key a q hq n
    rw [qPoch_eq_finite] at hv
    calc
      (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n *
          RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n) *
          (1 - a * q ^ (4 * n + 1)) * a ^ n * q ^ (5 * n ^ 2 + n) *
          RNotes.qPochhammerInfinity (-b * q ^ (2 * n + 1)) q /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n
          = (-1 : ℂ) ^ n *
              (RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n *
                (1 - a * q ^ (4 * n + 1))) *
              RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n) *
              a ^ n * q ^ (5 * n ^ 2 + n) *
              RNotes.qPochhammerInfinity (-b * q ^ (2 * n + 1)) q /
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
      _ = (-1 : ℂ) ^ n *
              ((1 - a * q) *
                RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation (a * q) (q ^ 2) n) *
              RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n) *
              a ^ n * q ^ (5 * n ^ 2 + n) *
              RNotes.qPochhammerInfinity (-b * q ^ (2 * n + 1)) q /
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by rw [hv]
      _ = (1 - a * q) *
              ((-1 : ℂ) ^ n *
                RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation (a * q) (q ^ 2) n *
                RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n) *
                a ^ n * q ^ (5 * n ^ 2 + n) *
                RNotes.qPochhammerInfinity (-b * q ^ (2 * n + 1)) q /
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) := by ring
  have hL : Summable (fun n : ℕ => ch04ScaledPoch b (-a * q) q n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) := by
    have hEuler : qPochInf q q ≠ 0 := by
      rw [qPochInf_eq]
      exact RNotes.eulerPochhammerInfinity_ne_zero q hq
    obtain ⟨Cq, hCq⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
    have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
    have hinf2 : qPochInf (a * q ^ 2) (q ^ 2) ≠ 0 := by
      rw [qPochInf_eq]
      apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
      · exact hq2
      · intro n
        rw [RNotes.finiteQPoch_eq_prod_range]
        apply Finset.prod_ne_zero_iff.mpr
        intro k hk
        have harg : (a * q ^ 2) * (q ^ 2) ^ k = a * q ^ (2 * k + 2) := by
          rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * k = 2 * k + 2 by omega]
        rw [harg]
        exact hregular k
    obtain ⟨Cq2, hCq2⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (a * q ^ 2) (q ^ 2) hq2 hinf2
    have hCq20 : 0 ≤ Cq2 := (norm_nonneg _).trans (hCq2 0)
    let K : ℝ := ‖b‖ + ‖a * q‖
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    let C : ℝ := Cq * Cq2
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hmajor : Summable (fun n : ℕ => C * (K ^ n * ‖q‖ ^ (n * (n + 1) / 2))) := by
      have h := RNotes.PartII.Chapter04.Entry_4_3_1.entry431_summable_pow_mul_triangular K q hK0 hq
      have h' : Summable (fun n : ℕ => K ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by
        apply h.congr
        intro n
        rw [norm_pow]
        rfl
      exact h'.mul_left C
    apply Summable.of_norm_bounded hmajor
    intro n
    have hH : ‖ch04ScaledPoch b (-a * q) q n‖ ≤ K ^ n := by
      rw [ch04ScaledPoch_eq_H a b q n]
      exact RNotes.PartII.Chapter04.Entry_4_3_1.norm_H_le a b q hq n
    have h1 : ‖qPoch q q n‖⁻¹ ≤ Cq := by
      rw [← norm_inv, qPoch_eq_finite]
      exact hCq n
    have h2 : ‖qPoch (a * q ^ 2) (q ^ 2) n‖⁻¹ ≤ Cq2 := by
      rw [← norm_inv, qPoch_eq_finite]
      exact hCq2 n
    simp only [norm_div, norm_mul, norm_pow]
    calc
      ‖ch04ScaledPoch b (-a * q) q n‖ * ‖q‖ ^ (n * (n + 1) / 2) /
          (‖qPoch q q n‖ * ‖qPoch (a * q ^ 2) (q ^ 2) n‖)
          = (‖ch04ScaledPoch b (-a * q) q n‖ * ‖q‖ ^ (n * (n + 1) / 2)) *
              (‖qPoch q q n‖⁻¹ * ‖qPoch (a * q ^ 2) (q ^ 2) n‖⁻¹) := by
            rw [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ (K ^ n * ‖q‖ ^ (n * (n + 1) / 2)) * (Cq * Cq2) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hH (by positivity)
            · exact mul_le_mul h1 h2 (by positivity) hCq0
            · positivity
            · positivity
      _ = C * (K ^ n * ‖q‖ ^ (n * (n + 1) / 2)) := by
            dsimp [C]; ring
  have hRcorr : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter04.Entry_4_3_1.correctedRightTerm a b q n) := by
    let R : ℝ := ‖a‖ + 1
    let Rv : ℝ := R * ‖q‖
    let Bv : ℝ := 1 + Rv * ‖q ^ 2‖
    let Bh : ℝ := ‖b‖ + R * ‖q‖
    let K : ℝ := Bv * Bh ^ 2 * R
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRv0 : 0 ≤ Rv := mul_nonneg hR0 (norm_nonneg q)
    have hBv0 : 0 ≤ Bv := by dsimp [Bv]; positivity
    have hBh0 : 0 ≤ Bh := by dsimp [Bh]; positivity
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    obtain ⟨Ct, hCt0, hCt⟩ :=
      RNotes.PartII.Chapter04.Entry_4_3_1.exists_rightTail_norm_bound q hq ‖b‖ (norm_nonneg b)
    have hEuler2 : qPochInf (q ^ 2) (q ^ 2) ≠ 0 := by
      rw [qPochInf_eq]
      exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
    obtain ⟨Cq, hCq⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (q ^ 2) (q ^ 2) hq2 hEuler2
    have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
    let D : ℝ := (1 + Rv) * Ct * Cq
    have hD0 : 0 ≤ D := by dsimp [D]; positivity
    have hmajor : Summable (fun n : ℕ =>
        D * (K ^ n * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n)) := by
      have h := RNotes.PartII.Chapter04.Entry_4_3_1.summable_pow_mul_sourceExponent K q hK0 hq
      have h' : Summable (fun n : ℕ =>
          K ^ n * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) := by
        apply h.congr
        intro n
        rw [norm_pow]
      exact h'.mul_left D
    apply Summable.of_norm_bounded hmajor
    intro n
    have haR : ‖a‖ ≤ R := by dsimp [R]; linarith
    have haq : ‖a * q‖ ≤ Rv := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right haR (norm_nonneg q)
    have hv := RNotes.PartII.Chapter04.Entry_4_2_16.norm_vwpContinuation_le
      (a * q) (q ^ 2) Rv hRv0 haq hq2 n
    have hH0 := RNotes.PartII.Chapter04.Entry_4_3_1.norm_H_le a b q hq (2 * n)
    have hbase : ‖b‖ + ‖a * q‖ ≤ Bh := by dsimp [Bh, Rv]; linarith
    have hH : ‖RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n)‖ ≤ (Bh ^ 2) ^ n := by
      calc
        _ ≤ (‖b‖ + ‖a * q‖) ^ (2 * n) := hH0
        _ ≤ Bh ^ (2 * n) := pow_le_pow_left₀ (by positivity) hbase (2 * n)
        _ = (Bh ^ 2) ^ n := by rw [pow_mul]
    have hapow : ‖a‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg a) haR n
    have htail := hCt b (le_refl _) n
    have hcore :
        ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) n‖ *
            ‖RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n)‖ * ‖a‖ ^ n ≤
          (1 + Rv) * K ^ n := by
      calc
        _ ≤ ((1 + Rv) * Bv ^ n) * (Bh ^ 2) ^ n * R ^ n :=
          mul_le_mul
            (mul_le_mul hv hH (norm_nonneg _) (by positivity))
            hapow (by positivity) (by positivity)
        _ = (1 + Rv) * K ^ n := by
          dsimp [Bv, K]
          rw [mul_pow, mul_pow]
          ring
    have htailEuler :
        ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n *
            ‖RNotes.PartII.Chapter04.Entry_4_3_1.rightTail b q n‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
          ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n * Ct * Cq := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left htail (pow_nonneg (norm_nonneg q) _))
        (hCq n) (norm_nonneg _) (by positivity)
    unfold RNotes.PartII.Chapter04.Entry_4_3_1.correctedRightTerm
    simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      _ = (‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) n‖ *
              ‖RNotes.PartII.Chapter04.Entry_4_3_1.H a b q (2 * n)‖ * ‖a‖ ^ n) *
              (‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n *
                ‖RNotes.PartII.Chapter04.Entry_4_3_1.rightTail b q n‖ *
                ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖) := by
            ring
      _ ≤ ((1 + Rv) * K ^ n) *
            (‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n * Ct * Cq) :=
          mul_le_mul hcore htailEuler (by positivity) (by positivity)
      _ = D * (K ^ n * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) := by
          dsimp [D]
          ring
  have hR : Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n *
      ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) *
      a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q /
      qPoch (q ^ 2) (q ^ 2) n) := by
    rw [hR_eq]
    exact hRcorr.mul_left (1 - a * q)
  refine ⟨hL, ?_⟩
  have htsum : (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (a * q) (q ^ 2) n *
      ch04ScaledPoch b (-a * q) q (2 * n) * (1 - a * q ^ (4 * n + 1)) *
      a ^ n * q ^ (5 * n ^ 2 + n) * qPochInf (-b * q ^ (2 * n + 1)) q /
      qPoch (q ^ 2) (q ^ 2) n) =
      qPochInf (a * q) q * (∑' n : ℕ, ch04ScaledPoch b (-a * q) q n *
        q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) := by
    rw [hR_eq]
    rw [tsum_mul_left]
    rw [← RNotes.PartII.Chapter04.Entry_4_3_1.correctedRightSeries]
    rw [← hident]
    rw [RNotes.PartII.Chapter04.Entry_4_3_1.leftSeries]
    rw [hL_eq]
    rw [prefactor_key a q hq]
    rw [qPochInf_eq]
    ring
  rw [← htsum]
  exact hR.hasSum
