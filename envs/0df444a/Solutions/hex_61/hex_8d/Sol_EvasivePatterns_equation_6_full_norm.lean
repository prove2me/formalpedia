-- Prove2me | solution 1 for EvasivePatterns.equation_6_full_norm
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:25:10.060332+00:00
-- url     : https://prove2.me/submissions/6afe4b99-f789-4ae6-abfb-57bd83b2a970

import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_3f.hex_6e.Def_EvasivePatterns_signedPeriodPoly
import Definitions.hex_31.hex_d0.Def_EvasivePatterns_l1Norm
set_option autoImplicit false
set_option maxHeartbeats 3000000
/- Original proof of the sign rule and full autocorrelation norm identity.
   The proof uses the registered period support and prefix-sign definitions unchanged. -/
namespace MaxA3bNorm
open EvasivePatterns Polynomial

lemma support_period (P : List Bool) {i : ℕ} (hi : i ∈ periodSupport P) :
    P.HasPeriod i := by
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact List.hasPeriod_zero P
  · exact (Finset.mem_filter.mp hi).2

lemma support_le (P : List Bool) {i : ℕ} (hi : i ∈ periodSupport P) : i ≤ P.length := by
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact Nat.zero_le _
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

lemma length_mem (P : List Bool) : P.length ∈ periodSupport P := by
  by_cases hz : P.length = 0
  · simp [periodSupport, hz]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, le_rfl⟩, ?_⟩
    exact List.hasPeriod_of_length_le P P.length le_rfl

lemma sign_abs (P : List Bool) (i : ℕ) : |prefixSign P i| = 1 := by
  simp [prefixSign, abs_pow]

lemma sign_square (P : List Bool) (i : ℕ) : prefixSign P i * prefixSign P i = 1 := by
  unfold prefixSign
  rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

lemma sign_ne (P : List Bool) (i : ℕ) : prefixSign P i ≠ 0 := by
  intro hz
  have h := sign_abs P i
  simp [hz] at h

lemma prefix_decomposition (P : List Bool) (i j : ℕ) (hi : P.HasPeriod i)
    (hij : i ≤ j) (hj : j ≤ P.length) :
    P.take j = P.take i ++ P.take (j - i) := by
  have hd : (P.drop i).take (j - i) = P.take (j - i) := by
    apply ((List.HasPeriod.drop_prefix i hi).take (j - i)).eq_of_length
    simp only [List.length_take, List.length_drop]
    omega
  calc
    P.take j = P.take (i + (j - i)) := by rw [Nat.add_sub_of_le hij]
    _ = P.take i ++ (P.drop i).take (j - i) := List.take_add
    _ = _ := by rw [hd]

lemma sign_rule (P : List Bool) {i j : ℕ} (hi : i ∈ periodSupport P)
    (hj : j ∈ periodSupport P) (hij : i ≤ j) :
    prefixSign P i * prefixSign P j = prefixSign P (j - i) := by
  have hd := prefix_decomposition P i j (support_period P hi) hij (support_le P hj)
  have he : prefixSign P j = prefixSign P i * prefixSign P (j - i) := by
    simp only [prefixSign, hd, List.count_append, pow_add]
  rw [he, ← mul_assoc, sign_square, one_mul]

lemma same_difference (P : List Bool) {i j i' j' : ℕ}
    (hi : i ∈ periodSupport P) (hj : j ∈ periodSupport P)
    (hi' : i' ∈ periodSupport P) (hj' : j' ∈ periodSupport P)
    (hd : (i : ℤ) - j = (i' : ℤ) - j') :
    prefixSign P i * prefixSign P j = prefixSign P i' * prefixSign P j' := by
  by_cases hij : i ≤ j
  · have hij' : i' ≤ j' := by omega
    rw [sign_rule P hi hj hij, sign_rule P hi' hj' hij']
    congr 1
    omega
  · have hji : j ≤ i := by omega
    have hji' : j' ≤ i' := by omega
    rw [mul_comm (prefixSign P i), sign_rule P hj hi hji,
      mul_comm (prefixSign P i'), sign_rule P hj' hi' hji']
    congr 1
    omega

lemma poly_coeff (P : List Bool) (k : ℕ) :
    (signedPeriodPoly P).coeff k = if k ∈ periodSupport P then prefixSign P k else 0 := by
  classical
  simp [signedPeriodPoly, Polynomial.coeff_C_mul_X_pow]

lemma poly_degree (P : List Bool) : (signedPeriodPoly P).natDegree = P.length := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [poly_coeff, if_neg]
    exact fun h => (not_lt_of_ge (support_le P h)) hk
  · rw [poly_coeff, if_pos (length_mem P)]
    exact sign_ne P P.length

lemma reflect_sum {ι : Type*} (F : Finset ι) (f : ι → Polynomial ℤ) (m : ℕ) :
    Polynomial.reflect m (∑ i ∈ F, f i) = ∑ i ∈ F, Polynomial.reflect m (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih => simp [Finset.sum_insert ha, Polynomial.reflect_add, ih]

lemma reverse_expansion (P : List Bool) :
    (signedPeriodPoly P).reverse =
      ∑ j ∈ periodSupport P, Polynomial.C (prefixSign P j) * Polynomial.X ^ (P.length - j) := by
  rw [Polynomial.reverse, poly_degree, signedPeriodPoly, reflect_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (support_le P hj)]

lemma product_expansion (P : List Bool) :
    signedPeriodPoly P * (signedPeriodPoly P).reverse =
      ∑ a ∈ (periodSupport P).product (periodSupport P),
        Polynomial.C (prefixSign P a.1 * prefixSign P a.2) *
          Polynomial.X ^ (a.1 + (P.length - a.2)) := by
  rw [reverse_expansion, signedPeriodPoly, Finset.product_eq_sprod, Finset.sum_product]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [map_mul, pow_add]
  ring

lemma abs_same_sum {ι : Type*} (F : Finset ι) (w : ι → ℤ)
    (hw : ∀ a ∈ F, |w a| = 1) (heq : ∀ a ∈ F, ∀ b ∈ F, w a = w b) :
    |∑ a ∈ F, w a| = (F.card : ℤ) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hs : (∑ b ∈ F, w b) = ∑ _b ∈ F, w a :=
      Finset.sum_congr rfl (fun b hb => heq b hb a ha)
    rw [hs, Finset.sum_const, nsmul_eq_mul, abs_mul, hw a ha]
    simp

lemma norm_monomial_sum {ι : Type*} (F : Finset ι) (d : ι → ℕ) (w : ι → ℤ)
    (hw : ∀ a ∈ F, |w a| = 1)
    (heq : ∀ a ∈ F, ∀ b ∈ F, d a = d b → w a = w b) :
    l1Norm (∑ a ∈ F, Polynomial.C (w a) * Polynomial.X ^ d a) = (F.card : ℤ) := by
  classical
  let Q : Polynomial ℤ := ∑ a ∈ F, Polynomial.C (w a) * Polynomial.X ^ d a
  have hc (k : ℕ) : Q.coeff k = ∑ a ∈ F.filter (fun a => d a = k), w a := by
    simp [Q, Polynomial.coeff_C_mul_X_pow, Finset.sum_filter, eq_comm]
  have hsupp : Q.support ⊆ F.image d := by
    intro k hk
    by_contra hnot
    have hz : Q.coeff k = 0 := by
      rw [hc]
      apply Finset.sum_eq_zero
      intro a ha
      exact (hnot (Finset.mem_image.mpr
        ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)).elim
    exact (Polynomial.mem_support_iff.mp hk) hz
  have habs (k : ℕ) : |Q.coeff k| = ((F.filter (fun a => d a = k)).card : ℤ) := by
    rw [hc]
    apply abs_same_sum
    · intro a ha
      exact hw a (Finset.mem_filter.mp ha).1
    · intro a ha b hb
      exact heq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  change (∑ k ∈ Q.support, |Q.coeff k|) = _
  calc
    _ = ∑ k ∈ F.image d, |Q.coeff k| := by
      apply Finset.sum_subset hsupp
      intro k hk hnot
      rw [Polynomial.notMem_support_iff.mp hnot, abs_zero]
    _ = ∑ k ∈ F.image d, ((F.filter (fun a => d a = k)).card : ℤ) :=
      Finset.sum_congr rfl (fun k _ => habs k)
    _ = (F.card : ℤ) := by
      exact_mod_cast (Finset.card_eq_sum_card_image d F).symm

lemma full_norm (P : List Bool) :
    l1Norm (signedPeriodPoly P * (signedPeriodPoly P).reverse) =
      ((periodSupport P).card : ℤ) ^ 2 := by
  rw [product_expansion]
  have h := norm_monomial_sum ((periodSupport P).product (periodSupport P))
    (fun a => a.1 + (P.length - a.2))
    (fun a => prefixSign P a.1 * prefixSign P a.2)
    (fun a ha => by rw [abs_mul, sign_abs, sign_abs]; norm_num)
    (fun a ha b hb hd => by
      obtain ⟨hai, haj⟩ := Finset.mem_product.mp ha
      obtain ⟨hbi, hbj⟩ := Finset.mem_product.mp hb
      apply same_difference P hai haj hbi hbj
      have hja := support_le P haj
      have hjb := support_le P hbj
      omega)
  simpa only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul, pow_two] using h

end MaxA3bNorm

open EvasivePatterns

/-- **Sign rule and the full-norm identity (6).** If `i, j ∈ S_P` and `i ≤ j`, periodicity gives
`q_i q_j = q_{j−i}`, where the right-hand side refers to the sign of the length-`(j − i)` prefix (not
necessarily a period). Thus all products contributing to a fixed coefficient of `Q_P(z) Q_P^*(z)` have
the same sign. In particular `‖Q_P Q_P^*‖₁ = |S_P|²` (6), where `Q^*(z) = z^{deg Q} Q(z^{−1})`.

Source: S. Faro, F. P. Marino, A. Pavone, *A Complete Characterization of Eventually Evasive Binary
Patterns*, manuscript (Nov. 2026), §2, display (6) and the sentences before it, printed p. 3 (PDF p. 4), lines 99–102.

**Formalization Note** Binary words are `List Bool`; the statement also holds for the empty word
(`S_P = {0}`, `Q_P = 1`), which is therefore not excluded. `q_j = prefixSign P j` for every length `j`.
The product `Q_P Q_P^*` has the term `q_i q_j z^{i + m − j}` for `i, j ∈ S_P`, so two products
contribute to the same coefficient exactly when `i − j = i' − j'`; `Q_P^*` is
`Polynomial.reverse`, which is `z^m Q_P(z^{−1})` since `deg Q_P = m`; `‖·‖₁` is `l1Norm`. -/
theorem solution (P : List Bool) :
    (∀ i ∈ periodSupport P, ∀ j ∈ periodSupport P, i ≤ j →
        prefixSign P i * prefixSign P j = prefixSign P (j - i)) ∧
      (∀ i ∈ periodSupport P, ∀ j ∈ periodSupport P, ∀ i' ∈ periodSupport P,
        ∀ j' ∈ periodSupport P, (i : ℤ) - j = (i' : ℤ) - j' →
          prefixSign P i * prefixSign P j = prefixSign P i' * prefixSign P j') ∧
      l1Norm (signedPeriodPoly P * (signedPeriodPoly P).reverse) =
        ((periodSupport P).card : ℤ) ^ 2 := by
  exact ⟨fun i hi j hj hij => MaxA3bNorm.sign_rule P hi hj hij,
    fun i hi j hj i' hi' j' hj' hd => MaxA3bNorm.same_difference P hi hj hi' hj' hd,
    MaxA3bNorm.full_norm P⟩


