-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:48.492506+00:00
-- url     : https://prove2.me/submissions/617356fe-2fd5-4474-b9d0-9993a0e47667

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_eb.Def_RNotes_PartII_Chapter04_Entry_4_3_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_2`

Title: Single-parameter Bailey specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.2, p. 90.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_2.literalIdentity`. rnote proves literalLeftSeries = literalRightSeries for ‖q‖<1 and (-a q^2;q^2)_n nonzero for all n (`correctedDomain`, same as the node's hregular since (-aq^2;q^2)_n = prod(1 + a q^(2k+2))). Left summand a^n q^(tri n)/(-a q^2;q^2)_n and right summand (q;q^2)_n (1 + a q^(4n+1)) a^(3n) q^(5n^2+n)/(-aq^2;q^2)_n are the node's. The proof goes through the (-a,a)-specialization of
Entry 4.3.1 and the denominator-cleared form (`Entry_4_3_2.correctedStatement`, valid for all a). Only the Summable/HasSum packaging is missing.
Difference: Node asks for Summable/HasSum while rnote states equality of tsums; summability of the series is not exported as a standalone theorem for this entry (the majorant bounds are used inside the continuity proofs only), so it would have to be re-proved.
Difference: node needs the right series to be summable with the same sum as the left series; rnote gives the tsum equality only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a q : ℂ) (hq : ‖q‖ < 1)
    (hregular : ∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0) :
    Summable (fun n : ℕ =>
      a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (3 * n) * q ^ (5 * n ^ 2 + n) / qPoch (-a * q ^ 2) (q ^ 2) n)
      ((∑' n : ℕ,
        a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n)) := by
  have hqPoch_prod : ∀ (x y : ℂ) (m : ℕ),
      RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
    intro x y m
    induction m with
    | zero => simp [RNotesQseries.qPoch_zero]
    | succ m ih =>
        rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]
  have hqPoch_eq : ∀ (x y : ℂ) (m : ℕ),
      qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
    intro x y m
    change qPoch x y m = RNotesQseries.qPoch x y m
    rw [hqPoch_prod]
    rfl
  -- Step 1: the rnote corrected domain.
  have hdom : RNotes.PartII.Chapter04.Entry_4_3_2.correctedDomain a q := by
    rw [RNotes.PartII.Chapter04.Entry_4_3_2.correctedDomain_iff_negSelfCorrectedDomain,
      RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfCorrectedDomain_iff_factors]
    exact ⟨by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq, hregular⟩
  -- Step 2: the literal identity.
  have hliteral := RNotes.PartII.Chapter04.Entry_4_3_2.literalIdentity a q hdom
  -- Step 3: summability of the denominator-free left core series.
  have hleftCore : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftCoreTerm a q n) := by
    let R : ℝ := ‖a‖ + 1
    have hR0 : 0 ≤ R := by positivity
    obtain ⟨C, hC0, hC⟩ :=
      RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.exists_negSelfEvenTail_norm_bound
        q hq R hR0
    have haR : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    have hmajor : Summable (fun n : ℕ =>
        C * (R ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
      (RNotes.PartII.Chapter04.Entry_4_3_1.entry431_summable_pow_mul_triangular
        R q hR0 (by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq)).mul_left C
    apply hmajor.of_norm_bounded
    intro n
    have htail := hC a haR n
    have hpow : ‖a‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg a) haR n
    have hqpow : 0 ≤ ‖q ^ RNotesQseries.triangular n‖ := norm_nonneg _
    have hfirst : ‖a‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ ≤
        R ^ n * ‖q ^ RNotesQseries.triangular n‖ :=
      mul_le_mul_of_nonneg_right hpow hqpow
    calc
      ‖RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftCoreTerm a q n‖
          = ‖a‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ *
              ‖RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenTail a q n‖ := by
        simp only [RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftCoreTerm,
          norm_mul, norm_pow]
      _ ≤ (R ^ n * ‖q ^ RNotesQseries.triangular n‖) * C := by
        exact mul_le_mul hfirst htail (norm_nonneg _) (by positivity)
      _ = C * (R ^ n * ‖q ^ RNotesQseries.triangular n‖) := by ring
  -- Step 4: summability of the denominator-free right core series.
  have hrightCore : Summable (fun n : ℕ =>
      RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm a q n) := by
    let R : ℝ := ‖a‖ + 1
    let K : ℝ := R ^ 3
    have hR0 : 0 ≤ R := by positivity
    have hK0 : 0 ≤ K := by positivity
    have haR : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    obtain ⟨Ct, hCt0, hCt⟩ :=
      RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.exists_negSelfEvenTail_norm_bound
        q hq R hR0
    obtain ⟨Cq, hCq⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
        q (q ^ 2) (RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q
          (by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq))
    have hCq0 : 0 ≤ Cq :=
      (norm_nonneg (RNotes.Upstream.finiteQPoch q (q ^ 2) 0)).trans (hCq 0)
    let D : ℝ := Cq * (1 + R) * Ct
    have hD0 : 0 ≤ D := by positivity
    have hmajor : Summable (fun n : ℕ =>
        D * (K ^ n * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n)) := by
      simpa only [norm_pow] using
        (RNotes.PartII.Chapter04.Entry_4_3_1.summable_pow_mul_sourceExponent
          K q hK0 (by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq)).mul_left D
    apply hmajor.of_norm_bounded
    intro n
    have hxpow0 : ‖a‖ ^ (3 * n) ≤ R ^ (3 * n) :=
      pow_le_pow_left₀ (norm_nonneg a) haR (3 * n)
    have hxpow : ‖a‖ ^ (3 * n) ≤ K ^ n := by
      calc
        ‖a‖ ^ (3 * n) ≤ R ^ (3 * n) := hxpow0
        _ = (R ^ 3) ^ n := by rw [pow_mul]
        _ = K ^ n := by rfl
    have hqpow : ‖q ^ (4 * n + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    have hlin : ‖1 + a * q ^ (4 * n + 1)‖ ≤ 1 + R := by
      calc
        ‖1 + a * q ^ (4 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (4 * n + 1)‖ :=
          norm_add_le _ _
        _ = 1 + ‖a‖ * ‖q ^ (4 * n + 1)‖ := by
          rw [norm_mul]; norm_num
        _ ≤ 1 + ‖a‖ := by
          gcongr
          simpa using (mul_le_mul_of_nonneg_left hqpow (norm_nonneg a))
        _ ≤ 1 + R := by gcongr
    have htail := hCt a haR n
    have h1 : ‖a‖ ^ (3 * n) * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ ≤
        K ^ n * Cq :=
      mul_le_mul hxpow (hCq n) (norm_nonneg _) (pow_nonneg hK0 n)
    have h2 : (‖a‖ ^ (3 * n) * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
          ‖1 + a * q ^ (4 * n + 1)‖ ≤ (K ^ n * Cq) * (1 + R) :=
      mul_le_mul h1 hlin (norm_nonneg _) (mul_nonneg (pow_nonneg hK0 n) hCq0)
    have h3 : ((‖a‖ ^ (3 * n) * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
          ‖1 + a * q ^ (4 * n + 1)‖) * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n ≤
        ((K ^ n * Cq) * (1 + R)) *
          ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg q) _)
    have h4 : (((‖a‖ ^ (3 * n) * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
          ‖1 + a * q ^ (4 * n + 1)‖) *
          ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) *
          ‖RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenTail a q n‖ ≤
        (((K ^ n * Cq) * (1 + R)) *
          ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) * Ct :=
      mul_le_mul h3 htail (norm_nonneg _) (by positivity)
    calc
      ‖RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm a q n‖
          = (((‖a‖ ^ (3 * n) * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + a * q ^ (4 * n + 1)‖) *
              ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) *
              ‖RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenTail a q n‖ := by
        simp only [RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm,
          norm_mul, norm_pow]
      _ ≤ (((K ^ n * Cq) * (1 + R)) *
            ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) * Ct := h4
      _ = D * (K ^ n * ‖q‖ ^ RNotes.PartII.Chapter04.Entry_4_3_1.sourceExponent n) := by
        dsimp [D]; ring
  -- Step 5: the even product is nonzero.
  have hprod : RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct a q ≠ 0 := by
    apply RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct_ne_zero
    rw [RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfCorrectedDomain_iff_factors]
    exact ⟨by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq, hregular⟩
  -- Step 6: summability of the literal left series.
  have hleft : Summable (fun n : ℕ =>
      a ^ n * q ^ (n * (n + 1) / 2) / qPoch (-a * q ^ 2) (q ^ 2) n) := by
    have hleftTerm : Summable (fun n : ℕ =>
        RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftTerm a q n) := by
      have h : (fun n : ℕ =>
          RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftTerm a q n) =
          (fun n : ℕ =>
            (1 / RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct a q) *
              RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfLeftCoreTerm a q n) := by
        funext n
        have hc := RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct_mul_leftTerm_eq_core
          a q (by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq) n (hdom.2 n)
        rw [← hc]
        field_simp [hprod]
      rw [h]
      exact hleftCore.mul_left _
    convert hleftTerm using 1
    funext n
    simp only [hqPoch_eq]
    rfl
  -- Step 7: summability of the literal right series.
  have hright : Summable (fun n : ℕ =>
      qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (3 * n) * q ^ (5 * n ^ 2 + n) / qPoch (-a * q ^ 2) (q ^ 2) n) := by
    have hrightTerm : Summable (fun n : ℕ =>
        RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm a q n) := hrightCore
    have hrightLiteral : Summable (fun n : ℕ =>
        RNotes.PartII.Chapter04.Entry_4_3_2.literalRightTerm a q n) := by
      have h : (fun n : ℕ =>
          RNotes.PartII.Chapter04.Entry_4_3_2.literalRightTerm a q n) =
          (fun n : ℕ =>
            (1 / RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct a q) *
              RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm a q n) := by
        funext n
        have hq2 : ‖q ^ 2‖ < 1 :=
          RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q
            (by simpa [RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain] using hq)
        have hsplit := RNotes.qPochhammerInfinity_eq_finite_mul_shift
          (-a * q ^ 2) (q ^ 2) hq2 n
        have hshift : (-a * q ^ 2) * (q ^ 2) ^ n = -a * q ^ (2 * n + 2) := by
          calc
            (-a * q ^ 2) * (q ^ 2) ^ n = (-a * q ^ 2) * q ^ (2 * n) := by
              rw [(pow_mul q 2 n).symm]
            _ = -a * q ^ (2 + 2 * n) := by rw [pow_add]; ring
            _ = -a * q ^ (2 * n + 2) := by rw [show 2 + 2 * n = 2 * n + 2 by omega]
        rw [hshift] at hsplit
        have htail_ne : RNotes.qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) ≠ 0 := by
          intro hzero
          have h := hsplit
          rw [hzero, mul_zero] at h
          exact hprod h
        unfold RNotes.PartII.Chapter04.Entry_4_3_2.literalRightTerm
          RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfRightTerm
          RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenProduct
          RNotes.PartII.Chapter04.Entry_4_3_2_Specialization.negSelfEvenTail
          RNotes.PartII.Chapter04.Entry_4_3_1.evenAQTail
        rw [hsplit]
        simp only [div_eq_mul_inv,
          RNotes.PartII.Chapter04.Entry_4_3_2.rightExponent_eq_entry431_sourceExponent]
        have hC : RNotes.qPochhammerInfinity (-(a * q ^ (2 * n + 2))) (q ^ 2) ≠ 0 := by
          convert htail_ne using 2
          ring
        field_simp [hdom.2 n, hC]
      rw [h]
      exact hrightCore.mul_left _
    convert hrightLiteral using 1
    funext n
    simp only [hqPoch_eq]
    rfl
  refine ⟨hleft, ?_⟩
  have hrightHas : HasSum (fun n : ℕ =>
      qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (3 * n) * q ^ (5 * n ^ 2 + n) / qPoch (-a * q ^ 2) (q ^ 2) n)
      (RNotes.PartII.Chapter04.Entry_4_3_2.literalLeftSeries a q) := by
    have h := hright.hasSum
    convert h using 1
    rw [hliteral]
    simp only [RNotes.PartII.Chapter04.Entry_4_3_2.literalRightSeries,
      RNotes.PartII.Chapter04.Entry_4_3_2.literalRightTerm]
    apply tsum_congr
    intro n
    simp only [hqPoch_eq]
    rfl
  convert hrightHas using 1
  simp only [RNotes.PartII.Chapter04.Entry_4_3_2.literalLeftSeries,
    RNotes.PartII.Chapter04.Entry_4_3_2.literalLeftTerm]
  apply tsum_congr
  intro n
  simp only [hqPoch_eq]
  rfl
