-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:55:46.842997+00:00
-- url     : https://prove2.me/submissions/5f9707ba-5e68-4c0f-9ec0-eaa1bfc9afe1

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_3_1_a`

Title: A square-exponent sum and a geometric tail.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.1, p. 46, eq. (2.3.1).
Follows from: only in part, from `RNotes.PartII.Chapter02.Entry_2_3_1.regularLocusIdentity`. rnote proves the identity only on the regular locus where the finite denominators of (a q;q) are nonzero, and needs norm (b q) < 1. The node is the form multiplied by (a q;q)_infinity with no admissibility hypothesis.
Difference: rnote assumes DenominatorAdmissible (a q) q; the node does not, so poles are not covered.
Difference: rnote needs norm (b*q) < 1 explicitly; check whether the node's domain implies it.
Difference: Related exported lemmas: firstRightTailTerm_summable, leftCoreTerm_summable, auxiliary_tsum_telescope.
-/
namespace RamanujanLostNotebook.PartII

open RNotes
open Filter Topology
open scoped BigOperators

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes
open Filter Topology
open scoped BigOperators
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1) :
    (∀ n : ℕ, Multipliable (fun k : ℕ => 1 - ((a * q) * q ^ n) * q ^ k)) ∧
    ∃ s : ℂ,
      HasSum (fun n : ℕ => b ^ (n + 1) * q ^ (n + 1) *
        qPochInf ((a * q) * q ^ (n + 1)) q) s ∧
      HasSum (fun n : ℕ => (a * b) ^ n * q ^ (n ^ 2) *
        qPochInf ((a * q) * q ^ n) q / qPoch (b * q) q n)
        (qPochInf (a * q) q + a * s) := by
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  have hA : ∀ n : ℕ, Multipliable (fun k : ℕ => 1 - ((a * q) * q ^ n) * q ^ k) := by
    intro n
    exact (RNotes.qPochhammer_converges ((a * q) * q ^ n) q hq).multipliable
  refine ⟨hA, ?_⟩
  -- Uniform bound on the infinite tails.
  have htail : Filter.Tendsto (fun n : ℕ => qPochInf ((a * q) * q ^ n) q) atTop (𝓝 1) :=
    RNotes.tendsto_qPochhammerInfinity_parameter_qpow (a * q) q hq
  obtain ⟨L, hL⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => qPochInf ((a * q) * q ^ n) q) htail).exists_norm_le
  have hRb : ∀ n : ℕ, ‖qPochInf ((a * q) * q ^ n) q‖ ≤ L := fun n => hL _ ⟨n, rfl⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hRb 0)
  -- Split a finite prefix off a tail, without division.
  have hsplit : ∀ n m : ℕ, qPochInf ((a * q) * q ^ n) q =
      RNotes.Upstream.finiteQPoch ((a * q) * q ^ n) q m *
        qPochInf ((a * q) * q ^ (n + m)) q := by
    intro n m
    have h : qPochInf ((a * q) * q ^ n) q =
        RNotes.Upstream.finiteQPoch ((a * q) * q ^ n) q m *
          qPochInf ((a * q) * q ^ n * q ^ m) q :=
      RNotes.qPochhammerInfinity_eq_finite_mul_shift ((a * q) * q ^ n) q hq m
    rwa [mul_assoc (a * q) (q ^ n) (q ^ m), ← pow_add q n m] at h
  let D : ℕ × ℕ → ℂ := fun p =>
    qPochInf ((a * q) * q ^ p.1) q * (a * b) ^ p.1 * q ^ (p.1 ^ 2) *
      RNotes.qBinomialTerm (q ^ p.1) q (b * q) p.2
  have hD : Summable D := by
    obtain ⟨C, hC0, hC⟩ :=
      RNotes.PartII.Chapter01.Entry_1_6_4.exists_power_qBinomialCoefficient_norm_bound q hq
    have hfirst : Summable (fun n : ℕ =>
        L * C * (‖a * b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        ‖a * b‖ q (norm_nonneg (a * b)) hq).mul_left (L * C)
    have hsecond : Summable (fun m : ℕ => ‖b * q‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg (b * q)) hbq
    have hmajor : Summable (fun p : ℕ × ℕ =>
        (L * C * (‖a * b‖ ^ p.1 * ‖q ^ RNotesQseries.triangular p.1‖)) *
          ‖b * q‖ ^ p.2) :=
      hfirst.mul_of_nonneg hsecond
        (fun n => mul_nonneg (mul_nonneg hL0 hC0)
          (mul_nonneg (pow_nonneg (norm_nonneg (a * b)) n) (norm_nonneg _)))
        (fun m => pow_nonneg (norm_nonneg (b * q)) m)
    apply hmajor.of_norm_bounded
    rintro ⟨n, m⟩
    have h2 := RNotes.PartII.Chapter01.Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
    calc
      ‖D (n, m)‖ = ‖qPochInf ((a * q) * q ^ n) q * (a * b) ^ n * q ^ (n ^ 2) *
          (RNotes.qBinomialCoefficient (q ^ n) q m * (b * q) ^ m)‖ := rfl
      _ = ‖qPochInf ((a * q) * q ^ n) q‖ * (‖a * b‖ ^ n * ‖q ^ (n ^ 2)‖) *
            (‖RNotes.qBinomialCoefficient (q ^ n) q m‖ * ‖b * q‖ ^ m) := by
        simp only [norm_mul, norm_pow]
        ring
      _ ≤ L * (‖a * b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖) *
            (C * ‖b * q‖ ^ m) :=
        mul_le_mul
          (mul_le_mul (hRb n)
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) n))
            (by positivity) hL0)
          (mul_le_mul_of_nonneg_right (hC n m) (pow_nonneg (norm_nonneg _) m))
          (by positivity) (by positivity)
      _ = (L * C * (‖a * b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖)) *
            ‖b * q‖ ^ m := by ring
  have hrow : ∀ n : ℕ, (∑' m : ℕ, D (n, m)) =
      (a * b) ^ n * q ^ (n ^ 2) * qPochInf ((a * q) * q ^ n) q / qPoch (b * q) q n := by
    intro n
    have h1 : (∑' m : ℕ, D (n, m)) =
        (qPochInf ((a * q) * q ^ n) q * (a * b) ^ n * q ^ (n ^ 2)) *
          RNotes.qBinomialSeries (q ^ n) q (b * q) := by
      change (∑' m : ℕ, (qPochInf ((a * q) * q ^ n) q * (a * b) ^ n * q ^ (n ^ 2)) *
        RNotes.qBinomialTerm (q ^ n) q (b * q) m) = _
      rw [RNotes.qBinomialSeries, tsum_mul_left]
    rw [h1, ← RNotes.PartII.Chapter01.Entry_1_6_4.reciprocal_finiteQPoch_eq_qBinomialSeries
      (b * q) q n hq hbq, ← hqPoch]
    ring
  have hterm : ∀ s j : ℕ, j ≤ s → D (j + 1, s - j) =
      (a * b ^ (s + 1) * q ^ (s + 1) * qPochInf ((a * q) * q ^ (s + 1)) q) *
        (RNotes.Upstream.gaussianBinomial q s j * a ^ j * q ^ (j * (j + 1)) *
          RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j)) := by
    intro s j hj
    have hi : j + 1 + (s - j) = s + 1 := by omega
    have hg : RNotes.qBinomialCoefficient (q ^ (j + 1)) q (s - j) =
        RNotes.Upstream.gaussianBinomial q s j := by
      rw [RNotes.PartII.Chapter01.Entry_1_6_4.power_qBinomialCoefficient_eq_gaussian
        q j (s - j) hq, show j + (s - j) = s by omega]
      have hsym := RNotes.Upstream.gaussianBinomial_symm q s (s - j) (by omega)
      rwa [show s - (s - j) = j by omega] at hsym
    have hp : (a * q) * q ^ (j + 1) = a * q ^ (j + 2) := by ring
    have hR := hsplit (j + 1) (s - j)
    rw [hi] at hR
    have hR' : qPochInf ((a * q) * q ^ (j + 1)) q =
        RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) *
          qPochInf ((a * q) * q ^ (s + 1)) q := by
      rw [hR, hp]
    have hb : b ^ (s + 1) = b ^ (j + 1) * b ^ (s - j) := by
      rw [← pow_add, hi]
    have hexp : (j + 1) ^ 2 + (s - j) = (s + 1) + j * (j + 1) := by
      have hsq : (j + 1) ^ 2 = j * (j + 1) + (j + 1) := by ring
      rw [hsq]
      omega
    have hqp : q ^ ((j + 1) ^ 2) * q ^ (s - j) =
        q ^ (s + 1) * q ^ (j * (j + 1)) := by
      rw [← pow_add, ← pow_add, hexp]
    change qPochInf ((a * q) * q ^ (j + 1)) q * (a * b) ^ (j + 1) * q ^ ((j + 1) ^ 2) *
      (RNotes.qBinomialCoefficient (q ^ (j + 1)) q (s - j) * (b * q) ^ (s - j)) = _
    rw [hg, hR', hb]
    linear_combination
      (RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) *
        qPochInf ((a * q) * q ^ (s + 1)) q * a ^ (j + 1) * b ^ (j + 1) *
        RNotes.Upstream.gaussianBinomial q s j * b ^ (s - j)) * hqp
  have hanti0 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, D p) =
      qPochInf (a * q) q := by
    simp [D]
  have hantiS : ∀ s : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), D p) =
        a * (b ^ (s + 1) * q ^ (s + 1) * qPochInf ((a * q) * q ^ (s + 1)) q) := by
    intro s
    have h0 : D (0, s + 1) = 0 := by
      change qPochInf ((a * q) * q ^ 0) q * (a * b) ^ 0 * q ^ (0 ^ 2) *
        (RNotes.qBinomialCoefficient (q ^ 0) q (s + 1) * (b * q) ^ (s + 1)) = 0
      rw [pow_zero q, RNotes.PartII.Chapter01.Entry_1_6_4.qBinomialCoefficient_one_succ,
        zero_mul, mul_zero]
    have h0' : D (0, s + 1 - 0) = 0 := h0
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), D p) =
        ∑ j ∈ Finset.range (s + 1), D (j + 1, s - j) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
        h0', add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [show s + 1 - (j + 1) = s - j by omega]
    calc
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), D p) =
          ∑ j ∈ Finset.range (s + 1), D (j + 1, s - j) := hsum
      _ = ∑ j ∈ Finset.range (s + 1),
            (a * b ^ (s + 1) * q ^ (s + 1) * qPochInf ((a * q) * q ^ (s + 1)) q) *
              (RNotes.Upstream.gaussianBinomial q s j * a ^ j * q ^ (j * (j + 1)) *
                RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j)) :=
        Finset.sum_congr rfl fun j hj =>
          hterm s j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = (a * b ^ (s + 1) * q ^ (s + 1) * qPochInf ((a * q) * q ^ (s + 1)) q) *
            RNotes.PartII.Chapter02.Entry_2_3_1.coefficientPolynomial a q s := by
        rw [RNotes.PartII.Chapter02.Entry_2_3_1.coefficientPolynomial, Finset.mul_sum]
      _ = a * (b ^ (s + 1) * q ^ (s + 1) * qPochInf ((a * q) * q ^ (s + 1)) q) := by
        rw [RNotes.PartII.Chapter02.Entry_2_3_1.coefficientPolynomial_eq_one]
        ring
  have hsR : Summable (fun n : ℕ => b ^ (n + 1) * q ^ (n + 1) *
      qPochInf ((a * q) * q ^ (n + 1)) q) := by
    have hgeom : Summable (fun n : ℕ => ‖b * q‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg (b * q)) hbq
    have hshift : Summable (fun n : ℕ => ‖b * q‖ ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => ‖b * q‖ ^ n) 1).2 hgeom
    apply (hshift.mul_left L).of_norm_bounded
    intro n
    calc
      ‖b ^ (n + 1) * q ^ (n + 1) * qPochInf ((a * q) * q ^ (n + 1)) q‖ =
          ‖qPochInf ((a * q) * q ^ (n + 1)) q‖ * ‖b * q‖ ^ (n + 1) := by
        simp only [norm_mul, norm_pow]
        ring
      _ ≤ L * ‖b * q‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hRb (n + 1)) (pow_nonneg (norm_nonneg _) _)
  have hgs : Summable (fun k : ℕ =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, D p) := by
    apply (summable_nat_add_iff
      (f := fun k : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, D p) 1).1
    exact (hsR.mul_left a).congr fun s => (hantiS s).symm
  have hval : (∑' p : ℕ × ℕ, D p) =
      qPochInf (a * q) q + a * ∑' n : ℕ, b ^ (n + 1) * q ^ (n + 1) *
        qPochInf ((a * q) * q ^ (n + 1)) q := by
    calc
      (∑' p : ℕ × ℕ, D p) =
          ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, D p :=
        RNotes.PartII.Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal D hD
      _ = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, D p) +
            ∑' s : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), D p :=
        hgs.tsum_eq_zero_add
      _ = qPochInf (a * q) q + ∑' s : ℕ, a * (b ^ (s + 1) * q ^ (s + 1) *
            qPochInf ((a * q) * q ^ (s + 1)) q) :=
        congrArg₂ (· + ·) hanti0 (tsum_congr hantiS)
      _ = _ := by rw [tsum_mul_left]
  have hiter : HasSum (fun n : ℕ => ∑' m : ℕ, D (n, m)) (∑' p : ℕ × ℕ, D p) :=
    hD.hasSum.prod_fiberwise fun n => (hD.prod_factor n).hasSum
  have hfun : (fun n : ℕ => ∑' m : ℕ, D (n, m)) = fun n : ℕ =>
      (a * b) ^ n * q ^ (n ^ 2) * qPochInf ((a * q) * q ^ n) q / qPoch (b * q) q n :=
    funext hrow
  rw [hfun, hval] at hiter
  exact ⟨_, hsR.hasSum, hiter⟩

