-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:32:38.294342+00:00
-- url     : https://prove2.me/submissions/e98c2ec1-3d7c-4cd4-abf4-3d2c7f9f095c

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_72.hex_32.Def_RNotes_PartII_Chapter06_Entry_6_3_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_3_5`

Title: Partial theta with odd Pochhammer numerator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.3.5, p. 119.
Follows from: `RNotes.PartII.Chapter06.Entry_6_3_5.regularLocusIdentity`. Same identity: sum (aq;q^2)_n q^n/(-q;q)_n = 2 sum (-1)^n a^n q^(n(n+1)) - (q;q^2)_inf (aq;q^2)_inf sum (-1)^n a^n q^(n(n+1))/(aq;q^2)_(n+1), for arbitrary complex a and |q|<1, requiring only (aq;q^2)_n nonzero for all n. The (-q;q)_n denominator is automatically nonzero (`relationToSource`, first conjunct), so the node's hden1 is redundant. rnote also proves the pole-safe `correctedIdentity` for all a.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Node's hden1 (qPoch (-q) q k nonzero) is not needed in rnote; it holds for |q|<1.
Difference: The node also concludes Summable and Multipliable conjuncts that are not part of the rnote theorem statement (rnote states only the equality of tsums); the Multipliable facts follow from the convergence lemmas for qPochhammerInfinity on the unit disk, and summability of the literal quotient terms has to be derived from the summability lemmas of the denominator-cleared series (see note).
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open RNotes.PartII.Chapter06
open RNotes.PartII.Chapter06.Entry_6_3_5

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

private lemma qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

private lemma thetaTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.PartII.Chapter06.Entry_6_3_1_Fubini.firstTerm_summable (-1) (-a) (q ^ 2) hq2
  apply h.congr
  intro n
  have h' := RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary.even_entry631_firstTerm a q n
  simp only [RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary.squaredBase] at h'
  exact h'

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open RNotes.PartII.Chapter06
open RNotes.PartII.Chapter06.Entry_6_3_5
theorem solution (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0)
    (hden2 : ∀ k : ℕ, qPoch (a * q) (q ^ 2) k ≠ 0) :
    (Summable (fun n : ℕ => (((qPoch (a * q) (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q n)))) ∧
    (Summable (fun n : ℕ => ((((-1) ^ n) * (a ^ n)) * (q ^ (n * (n + 1)))))) ∧
    (Summable (fun n : ℕ => (((((-1) ^ n) * (a ^ n)) * (q ^ (n * (n + 1)))) / (qPoch (a * q) (q ^ 2) (n + 1))))) ∧
    (Multipliable (fun k : ℕ => 1 - q * (q ^ 2) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (a * q) * (q ^ 2) ^ k)) ∧
    ((∑' n : ℕ, (((qPoch (a * q) (q ^ 2) n) * (q ^ n)) / (qPoch (-q) q n))) = ((2 * (∑' n : ℕ, ((((-1) ^ n) * (a ^ n)) * (q ^ (n * (n + 1)))))) - (((qPochInf q (q ^ 2)) * (qPochInf (a * q) (q ^ 2))) * (∑' n : ℕ, (((((-1) ^ n) * (a ^ n)) * (q ^ (n * (n + 1)))) / (qPoch (a * q) (q ^ 2) (n + 1))))))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hreg : LiteralAdmissible a q := by
    intro n
    have h := hden2 n
    rw [qPoch_eq_finite] at h
    simpa only [Entry_6_3_5_Auxiliary.squaredBase] using h
  have h1 : Summable (fun n : ℕ =>
      ((qPoch (a * q) (q ^ 2) n * q ^ n) / qPoch (-q) q n)) := by
    obtain ⟨C1, hC1⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * q) (q ^ 2) hq2
    have hinf : RNotes.qPochhammerInfinity (-q) q ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
        (fun n => by rw [← qPoch_eq_finite]; exact hden1 n)
    obtain ⟨C2, hC2⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hinf
    have hscore : Summable (fun n : ℕ => C1 * C2 * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C1 * C2)
    apply Summable.of_norm_bounded hscore
    intro n
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_inv]
    have h1' : ‖qPoch (a * q) (q ^ 2) n‖ ≤ C1 := by
      rw [qPoch_eq_finite]
      exact hC1 n
    have h2' : ‖qPoch (-q) q n‖⁻¹ ≤ C2 := by
      rw [qPoch_eq_finite]
      simpa [norm_inv] using hC2 n
    calc
      ‖qPoch (a * q) (q ^ 2) n‖ * ‖q‖ ^ n * ‖qPoch (-q) q n‖⁻¹
          ≤ (C1 * ‖q‖ ^ n) * C2 := by
            have hC1nn : 0 ≤ C1 := le_trans (norm_nonneg _) h1'
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right h1' (pow_nonneg (norm_nonneg q) n))
              h2' (inv_nonneg.mpr (norm_nonneg _))
              (mul_nonneg hC1nn (pow_nonneg (norm_nonneg q) n))
      _ = C1 * C2 * ‖q‖ ^ n := by ring
  have h2 : Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) :=
    thetaTerm_summable a q hq
  have h3 : Summable (fun n : ℕ =>
      ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) / qPoch (a * q) (q ^ 2) (n + 1)) := by
    have hinf : RNotes.qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) (q ^ 2) hq2
        (fun n => by rw [← qPoch_eq_finite]; exact hden2 n)
    obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) (q ^ 2) hq2 hinf
    have htheta : Summable (fun n : ℕ =>
        ‖(-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))‖) := by
      have h := (RNotes.PartII.Chapter06.Entry_6_3_1_Fubini.firstTerm_summable (-1) (-a) (q ^ 2) hq2).norm
      apply h.congr
      intro n
      have h' := RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary.even_entry631_firstTerm a q n
      simp only [RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary.squaredBase] at h'
      rw [h']
      rfl
    apply Summable.of_norm_bounded (htheta.mul_left C)
    intro n
    rw [div_eq_mul_inv, norm_mul, norm_inv]
    have hC' : ‖qPoch (a * q) (q ^ 2) (n + 1)‖⁻¹ ≤ C := by
      rw [qPoch_eq_finite]
      simpa [norm_inv] using hC (n + 1)
    calc
      ‖(-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))‖ * ‖qPoch (a * q) (q ^ 2) (n + 1)‖⁻¹
          ≤ ‖(-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))‖ * C :=
            mul_le_mul_of_nonneg_left hC' (norm_nonneg _)
      _ = C * ‖(-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))‖ := by ring
  have h4 : Multipliable (fun k : ℕ => 1 - q * (q ^ 2) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor q (q ^ 2))
    exact (RNotes.qPochhammer_converges q (q ^ 2) hq2).multipliable
  have h5 : Multipliable (fun k : ℕ => 1 - (a * q) * (q ^ 2) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (a * q) (q ^ 2))
    exact (RNotes.qPochhammer_converges (a * q) (q ^ 2) hq2).multipliable
  have h6 : (∑' n : ℕ, ((qPoch (a * q) (q ^ 2) n * q ^ n) / qPoch (-q) q n)) =
      2 * (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)))) -
        ((qPochInf q (q ^ 2) * qPochInf (a * q) (q ^ 2)) *
          (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) /
            qPoch (a * q) (q ^ 2) (n + 1))) := by
    have hp := regularLocusIdentity a q hq hreg
    unfold literalStatement at hp
    have hleft : (∑' n : ℕ, ((qPoch (a * q) (q ^ 2) n * q ^ n) / qPoch (-q) q n)) =
        leftSeries a q := by
      unfold leftSeries
      apply tsum_congr
      intro n
      change qPoch (a * q) (q ^ 2) n * q ^ n / qPoch (-q) q n =
        Upstream.finiteQPoch (a * q) (q ^ 2) n * q ^ n /
          Upstream.finiteQPoch (-q) q n
      simp only [qPoch_eq_finite]
    have htheta : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)))) =
        thetaSeries a q := by
      unfold thetaSeries
      apply tsum_congr
      intro n
      change (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)) =
        Entry_6_3_5_Auxiliary.thetaTerm a q n
      rfl
    have haux : (∑' n : ℕ, ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) /
        qPoch (a * q) (q ^ 2) (n + 1)) = auxLiteralSeries a q := by
      unfold auxLiteralSeries
      apply tsum_congr
      intro n
      change ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) /
        qPoch (a * q) (q ^ 2) (n + 1) =
          ((-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))) /
            Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1)
      simp only [qPoch_eq_finite]
    have hprod : qOddProduct q * aProduct a q =
        qPochInf q (q ^ 2) * qPochInf (a * q) (q ^ 2) := by
      rw [qPochInf_eq, qPochInf_eq]
      rfl
    rw [hleft, htheta, haux]
    rw [hp]
    rw [hprod]
  exact ⟨h1, h2, h3, h4, h5, h6⟩
