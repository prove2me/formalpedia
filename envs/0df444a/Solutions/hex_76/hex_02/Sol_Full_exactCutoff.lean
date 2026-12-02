-- Prove2me | solution 1 for Full.exactCutoff
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T10:51:01.055476+00:00
-- url     : https://prove2.me/submissions/711eb1c7-01b3-4ea5-997e-79984c7bf70f

import Definitions.hex_95.hex_ab.Def_T69P06HighOrderJet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Colex

-- Source module: JetProof
namespace Full

/-- The prescribed substitution sends each transformed variable to its jet. -/
theorem jetPolynomial_X {k l r : ℕ} (i : Fin k) :
    jetPolynomial (k := k) (l := l) (r := r) (MvPolynomial.X i) =
      jetSubstitution (k := k) (l := l) (r := r) i := by
  simp [jetPolynomial]

/-- The Boolean generator is evaluated by applying the Boolean polynomial
operation to the substituted jet. -/
theorem jetPolynomial_booleanGenerator {k l r : ℕ} (i : Fin k) :
    jetPolynomial (k := k) (l := l) (r := r)
      (booleanGenerator (k := k) (l := l) i) =
      (jetSubstitution (k := k) (l := l) (r := r) i) ^ 2 +
        jetSubstitution (k := k) (l := l) (r := r) i := by

  simp [jetPolynomial, booleanGenerator]

private theorem square_add_add_charTwo {R : Type*} [CommRing R]
    (htwo : (2 : R) = 0) (x y : R) :
    (x + y) ^ 2 + (x + y) = (x ^ 2 + x) + (y ^ 2 + y) := by
  have hdouble (z : R) : z + z = 0 := by
    calc
      z + z = (2 : R) * z := by ring
      _ = 0 := by rw [htwo]; simp
  calc
    (x + y) ^ 2 + (x + y) =
        x ^ 2 + (x * y + y * x) + y ^ 2 + x + y := by ring
    _ = (x ^ 2 + x) + (y ^ 2 + y) := by
      rw [mul_comm y x, hdouble (x * y)]
      simp only [zero_add, add_zero]
      ac_rfl

private theorem add_shuffle_cancel {R : Type*} [AddCommMonoid R]
    (a b c : R) : (a + c) + (b + c) = (a + b) + (c + c) := by
  ac_rfl



private theorem jetSubstitution_succ {k l r : ℕ} (i : Fin k) :
    jetSubstitution (k := k) (l := l) (r := r + 1) i =
      jetSubstitution (k := k) (l := l) (r := r) i +
        Polynomial.X ^ (2 ^ r) *
          Polynomial.C ((booleanGenerator (k := k) (l := l) i) ^ (2 ^ r)) := by
  simp only [jetSubstitution, Fin.sum_univ_castSucc]
  simp
  ring

/-- The Boolean operation on the jet telescopes to one low-order term and
one tail term at the truncation boundary. -/
theorem jetSubstitution_booleanGenerator {k l r : ℕ} (i : Fin k) :
    (jetSubstitution (k := k) (l := l) (r := r) i) ^ 2 +
        jetSubstitution (k := k) (l := l) (r := r) i =
      (1 + Polynomial.X) *
          Polynomial.C (booleanGenerator (k := k) (l := l) i) +
        Polynomial.X ^ (2 ^ r) *
          Polynomial.C
            ((booleanGenerator (k := k) (l := l) i) ^ (2 ^ r)) := by
  have hF2 : (2 : F2) = 0 := by
    exact CharTwo.two_eq_zero
  have hCoeff : (2 : Coeff l) = 0 := by
    change (2 : MvPolynomial (Fin l) F2) = 0
    calc
      _ = MvPolynomial.C (2 : F2) :=
        (map_natCast
          (MvPolynomial.C : F2 →+* MvPolynomial (Fin l) F2) 2).symm
      _ = MvPolynomial.C 0 := congrArg
        (MvPolynomial.C : F2 →+* MvPolynomial (Fin l) F2) hF2
      _ = 0 := map_zero (MvPolynomial.C : F2 →+* MvPolynomial (Fin l) F2)
  have hPoly : (2 : Poly k l) = 0 := by
    change (2 : MvPolynomial (Fin k) (Coeff l)) = 0
    calc
      _ = MvPolynomial.C (2 : Coeff l) :=
        (map_natCast
          (MvPolynomial.C : Coeff l →+* MvPolynomial (Fin k) (Coeff l)) 2).symm
      _ = MvPolynomial.C 0 := congrArg
        (MvPolynomial.C : Coeff l →+* MvPolynomial (Fin k) (Coeff l)) hCoeff
      _ = 0 := map_zero
        (MvPolynomial.C : Coeff l →+* MvPolynomial (Fin k) (Coeff l))
  have htwo : (2 : Polynomial (Poly k l)) = 0 := by
    calc
      _ = Polynomial.C (2 : Poly k l) :=
        (map_natCast
          (Polynomial.C : Poly k l →+* Polynomial (Poly k l)) 2).symm
      _ = Polynomial.C 0 := congrArg
        (Polynomial.C : Poly k l →+* Polynomial (Poly k l)) hPoly
      _ = 0 := map_zero (Polynomial.C : Poly k l →+* Polynomial (Poly k l))
  have hdouble (z : Polynomial (Poly k l)) : z + z = 0 := by
    calc
      z + z = (2 : Polynomial (Poly k l)) * z := by ring
      _ = 0 := by rw [htwo]; simp
  induction r with
  | zero =>
      simp [jetSubstitution]
      rw [show
        (Polynomial.C (MvPolynomial.X i)) ^ 2 +
            Polynomial.C (MvPolynomial.X i) =
          Polynomial.C (booleanGenerator (k := k) (l := l) i) by
          simp [booleanGenerator]]
      rw [add_mul, one_mul]
      rw [mul_comm (Polynomial.C (booleanGenerator (k := k) (l := l) i)) Polynomial.X,
        add_assoc, hdouble]
      simp
  | succ r ih =>
      rw [jetSubstitution_succ]
      have htail :
          (Polynomial.X ^ (2 ^ r) *
              Polynomial.C
                ((booleanGenerator (k := k) (l := l) i) ^ (2 ^ r))) ^ 2 =
            Polynomial.X ^ (2 ^ (r + 1)) *
              Polynomial.C
                ((booleanGenerator (k := k) (l := l) i) ^ (2 ^ (r + 1))) := by
        have hexp : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
        rw [hexp]
        simp only [mul_pow, map_pow, ← pow_mul]
      rw [square_add_add_charTwo (R := Polynomial (Poly k l)) htwo]
      rw [ih, htail]
      rw [add_shuffle_cancel]
      rw [hdouble]
      simp


theorem jetPolynomial_add {k l r : ℕ} (p q : Poly k l) :
    jetPolynomial (k := k) (l := l) (r := r) (p + q) =
      jetPolynomial (k := k) (l := l) (r := r) p +
        jetPolynomial (k := k) (l := l) (r := r) q := by
  simp [jetPolynomial]

/-- The jet substitution preserves multiplication and powers. -/
theorem jetPolynomial_mul {k l r : ℕ} (p q : Poly k l) :
    jetPolynomial (k := k) (l := l) (r := r) (p * q) =
      jetPolynomial (k := k) (l := l) (r := r) p *
        jetPolynomial (k := k) (l := l) (r := r) q := by
  simp [jetPolynomial]

theorem jetPolynomial_pow {k l r : ℕ} (p : Poly k l) (n : ℕ) :
    jetPolynomial (k := k) (l := l) (r := r) (p ^ n) =
      (jetPolynomial (k := k) (l := l) (r := r) p) ^ n := by
  simp [jetPolynomial]

/-- Ideal-power monomial generators have an explicit jet image. -/
theorem jetPolynomial_booleanGenerator_pow {k l r : ℕ} (i : Fin k) (n : ℕ) :
    jetPolynomial (k := k) (l := l) (r := r)
        ((booleanGenerator (k := k) (l := l) i) ^ n) =
      ((jetSubstitution (k := k) (l := l) (r := r) i) ^ 2 +
        jetSubstitution (k := k) (l := l) (r := r) i) ^ n := by
  rw [jetPolynomial_pow, jetPolynomial_booleanGenerator]

/-- Residuals are additive, so a degree-controlled ideal-power
representation can be analyzed summand by summand. -/
theorem frobeniusJetResidual_add {k l r : ℕ} (p q : Poly k l) :
    frobeniusJetResidual (k := k) (l := l) (r := r) (p + q) =
      frobeniusJetResidual (k := k) (l := l) (r := r) p +
        frobeniusJetResidual (k := k) (l := l) (r := r) q := by
  simp only [frobeniusJetResidual, jetPolynomial_add, Polynomial.coeff_add,
    Finset.sum_add_distrib]


/-- There are no bit positions in the empty truncation. -/
theorem lowZeroCount_zero (a : ℕ) : lowZeroCount a 0 = 0 := by
  simp [lowZeroCount]

end Full

-- Source module: JetProofCombinatorics
open scoped BigOperators

namespace Full

/-- The sum of the first `N` coefficients of a polynomial over `F₂`. -/
def prefixCoeffSum (N : ℕ) (p : Polynomial F2) : F2 :=
  ∑ j ∈ Finset.range N, p.coeff j

/-- Multiplication by `X^s` shifts a coefficient prefix by `s`. -/
private theorem prefixShift (p : Polynomial F2) :
    ∀ N s, s ≤ N →
      (∑ j ∈ Finset.range N, (p * Polynomial.X ^ s).coeff j) =
        ∑ m ∈ Finset.range (N - s), p.coeff m := by
  intro N
  induction N with
  | zero =>
      intro s hs
      have hs0 : s = 0 := by lia
      subst s
      simp
  | succ N ih =>
      intro s hs
      by_cases hle : s ≤ N
      · rw [Finset.sum_range_succ]
        rw [ih s hle]
        have hlast : (p * Polynomial.X ^ s).coeff N = p.coeff (N - s) := by
          rw [Polynomial.coeff_mul_X_pow']
          simp [hle]
        rw [hlast, Nat.succ_sub hle, Finset.sum_range_succ]
      · have hsEq : s = N + 1 := by lia
        subst s
        rw [Nat.sub_self]
        simp
        apply Finset.sum_eq_zero
        intro j hj
        rw [Polynomial.coeff_mul_X_pow']
        have hjlt : j < N + 1 := Finset.mem_range.mp hj
        have hnot : ¬ N + 1 ≤ j := by lia
        simp [hnot]

/-- A partial row sum of Pascal's triangle, reduced in characteristic two. -/
private theorem choosePrefixModTwo (a q : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.range (q + 1), (Nat.choose a m : F2)) =
      (Nat.choose (a - 1) q : F2) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show Nat.succ q + 1 = (q + 1) + 1 by rfl]
      rw [Finset.sum_range_succ, ih]
      have hchooseNat : Nat.choose a (q + 1) =
          Nat.choose (a - 1) q + Nat.choose (a - 1) (q + 1) := by
        have haSucc : Nat.succ (a - 1) = a := by
          simpa using Nat.sub_add_cancel ha
        calc
          Nat.choose a (q + 1) =
              Nat.choose (Nat.succ (a - 1)) (q + 1) :=
            congrArg (fun n => Nat.choose n (q + 1)) haSucc.symm
          _ = Nat.choose (a - 1) q + Nat.choose (a - 1) (q + 1) :=
            Nat.choose_succ_succ (a - 1) q
      rw [hchooseNat, Nat.cast_add]
      exact CharTwo.add_cancel_left _ _

/-- The truncated coefficient sum of `(1 + X)^a X^s` is the indicated
binomial coefficient in `F₂`. -/
theorem prefixCoeffSum_one_add_X_pow_mul_X_pow
    (a r s : ℕ) (ha : 1 ≤ a) (hs : s < 2 ^ r) :
    prefixCoeffSum (2 ^ r)
      (((1 + Polynomial.X : Polynomial F2) ^ a) * Polynomial.X ^ s) =
        (Nat.choose (a - 1) (2 ^ r - 1 - s) : F2) := by
  have hsle : s ≤ 2 ^ r := Nat.le_of_lt hs
  have hshift := prefixShift ((1 + Polynomial.X : Polynomial F2) ^ a) (2 ^ r) s hsle
  have hq : 2 ^ r - s = (2 ^ r - 1 - s) + 1 := by lia
  unfold prefixCoeffSum
  rw [hshift, hq]
  simp only [Polynomial.coeff_one_add_X_pow]
  exact choosePrefixModTwo a (2 ^ r - 1 - s) ha

private theorem choose_binary_digit (n k : ℕ) (hn : n < 2) (hk : k < 2) :
    Nat.choose n k = if k ≤ n then 1 else 0 := by
  have hn_cases : n = 0 ∨ n = 1 := by lia
  have hk_cases : k = 0 ∨ k = 1 := by lia
  rcases hn_cases with hn0 | hn1
  · subst n
    rcases hk_cases with hk0 | hk1
    · subst k
      norm_num
    · subst k
      norm_num
  · subst n
    rcases hk_cases with hk0 | hk1
    · subst k
      norm_num
    · subst k
      norm_num

/-- Lucas factors are indicators of digitwise containment of binary supports. -/
theorem lucasFactors_bitIndicators (n k r : ℕ) :
    (∏ i ∈ Finset.range r,
        Nat.choose (n / 2 ^ i % 2) (k / 2 ^ i % 2)) =
      ∏ i ∈ Finset.range r,
        if k / 2 ^ i % 2 ≤ n / 2 ^ i % 2 then 1 else 0 := by
  apply Finset.prod_congr rfl
  intro i hi
  exact choose_binary_digit _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Lucas factorization of the binomial coefficient obtained above, with the
upper, higher-digit factor simplified because the lower index is below `2^r`. -/
theorem prefixCoeffSum_one_add_X_pow_lucas
    (a r s : ℕ) (ha : 1 ≤ a) (hs : s < 2 ^ r) :
    Nat.choose (a - 1) (2 ^ r - 1 - s) ≡
      ∏ i ∈ Finset.range r,
        Nat.choose ((a - 1) / 2 ^ i % 2) ((2 ^ r - 1 - s) / 2 ^ i % 2)
      [MOD 2] := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : 2 ^ r - 1 - s < 2 ^ r := by lia
  rw [← Int.natCast_modEq_iff]
  simpa [Nat.div_eq_of_lt hq] using
    (Choose.choose_modEq_choose_mul_prod_range_choose
      (n := a - 1) (k := 2 ^ r - 1 - s) (p := 2) r)

/-- The low-digit cutoff is zero exactly when every low bit is set. -/
theorem lowZeroCount_eq_zero_iff_all_low_bits_set (a r : ℕ) :
    lowZeroCount a r = 0 ↔
      ∀ i : Fin r, Nat.testBit (a - 1) i.val = true := by
  simp [lowZeroCount, Finset.card_eq_zero]

/-- The unshifted frontier coefficient prefix and its general-depth Lucas
factorization. This is the scalar coefficient controlling a generator
power before multiplication by its Boolean-generator coefficient. -/
theorem frontier_prefix_lucas (a r : ℕ) (ha : 1 ≤ a) :
    prefixCoeffSum (2 ^ r) ((1 + Polynomial.X : Polynomial F2) ^ a) =
        (Nat.choose (a - 1) (2 ^ r - 1) : F2) ∧
      Nat.choose (a - 1) (2 ^ r - 1) ≡
        ∏ i ∈ Finset.range r,
          Nat.choose ((a - 1) / 2 ^ i % 2) ((2 ^ r - 1) / 2 ^ i % 2)
          [MOD 2] := by
  constructor
  · simpa using
      (prefixCoeffSum_one_add_X_pow_mul_X_pow a r 0 ha (by positivity))
  · simpa using prefixCoeffSum_one_add_X_pow_lucas a r 0 ha (by positivity)
end Full

-- Source module: JetBoundary
open scoped BigOperators

namespace Full

private theorem pow_add_X_pow_factor {R : Type*} [CommRing R]
    (A B : Polynomial R) (N n : ℕ) :
    ∃ T : Polynomial R,
      (A + Polynomial.X ^ N * B) ^ n = A ^ n + Polynomial.X ^ N * T := by
  induction n with
  | zero =>
      exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨T * A + A ^ n * B + Polynomial.X ^ N * T * B, ?_⟩
      rw [pow_succ, hT]
      ring

/-- Terms divisible by `X^N` cannot change any coefficient prefix below N.
The factorization lemma makes this hold for every power of a truncated jet. -/
theorem prefixCoeffSum_pow_add_X_pow {R : Type*} [CommRing R]
    (A B : Polynomial R) (N n : ℕ) :
    (∑ j ∈ Finset.range N,
        ((A + Polynomial.X ^ N * B) ^ n).coeff j) =
      ∑ j ∈ Finset.range N, (A ^ n).coeff j := by
  obtain ⟨T, hT⟩ := pow_add_X_pow_factor A B N n
  rw [hT]
  simp only [Polynomial.coeff_add, Finset.sum_add_distrib]
  have hzero :
      (∑ j ∈ Finset.range N, (Polynomial.X ^ N * T).coeff j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [mul_comm (Polynomial.X ^ N) T, Polynomial.coeff_mul_X_pow']
    simp [Nat.not_le.mpr (Finset.mem_range.mp hj)]
  rw [hzero, add_zero]


/-- At depth zero the jet is the constant polynomial whose coefficient
is the original polynomial. -/
theorem jetPolynomial_zero_depth {k l : ℕ} (p : Poly k l) :
    jetPolynomial (k := k) (l := l) (r := 0) p = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [jetPolynomial]
  | add p q hp hq => simp [jetPolynomial_add, hp, hq]
  | mul_X p i hp =>
      rw [jetPolynomial_mul, jetPolynomial_X, hp]
      simp [jetSubstitution]

/-- The zero-depth residual is exactly the input polynomial. -/
theorem residual_zero_depth {k l : ℕ} (p : Poly k l) :
    frobeniusJetResidual (k := k) (l := l) (r := 0) p = p := by
  simp [frobeniusJetResidual, jetPolynomial_zero_depth]

/-- The one-variable Boolean generator has total degree two. -/
theorem one_booleanGenerator_degree :
    (booleanGenerator (k := 1) (l := 0) (0 : Fin 1)).totalDegree = 2 := by
  unfold booleanGenerator
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  exact MvPolynomial.totalDegree_X_pow _ _

/-- For every admissible ideal power, the cutoff equivalence holds at r=0.
The witness is the a-th power of the one-variable Boolean generator. -/
theorem exactCutoff_zero_depth (a e : ℕ) (ha : 1 ≤ a) (he : 2 * a ≤ e) :
    ((∀ k l : ℕ, ∀ p : Poly k l,
        p ∈ (booleanIdeal k l) ^ a →
        MvPolynomial.totalDegree p ≤ e →
        frobeniusJetResidual (k := k) (l := l) (r := 0) p = 0) ↔
      lowZeroCount a 0 > e - 2 * a) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgen : booleanGenerator (k := 1) (l := 0) (0 : Fin 1) ∈
      booleanIdeal 1 0 := by
    apply Ideal.subset_span
    exact Set.mem_range_self (0 : Fin 1)
  have hgenne : booleanGenerator (k := 1) (l := 0) (0 : Fin 1) ≠ 0 := by
    intro hz
    have hd := one_booleanGenerator_degree
    rw [hz] at hd
    simp at hd
  have hne : (booleanGenerator (k := 1) (l := 0) (0 : Fin 1)) ^ a ≠ 0 :=
    pow_ne_zero a hgenne
  have hmem : (booleanGenerator (k := 1) (l := 0) (0 : Fin 1)) ^ a ∈
      (booleanIdeal 1 0) ^ a := Ideal.pow_mem_pow hgen a
  have hdegree : ((booleanGenerator (k := 1) (l := 0) (0 : Fin 1)) ^ a).totalDegree ≤ e := by
    calc
      _ ≤ a * (booleanGenerator (k := 1) (l := 0) (0 : Fin 1)).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ = 2 * a := by rw [one_booleanGenerator_degree]; omega
      _ ≤ e := he
  have hnot : ¬ (∀ k l : ℕ, ∀ p : Poly k l,
        p ∈ (booleanIdeal k l) ^ a →
        MvPolynomial.totalDegree p ≤ e →
        frobeniusJetResidual (k := k) (l := l) (r := 0) p = 0) := by
    intro h
    have hv := h 1 0 _ hmem hdegree
    rw [residual_zero_depth] at hv
    exact hne hv
  have hright : ¬ lowZeroCount a 0 > e - 2 * a := by simp [lowZeroCount]
  exact iff_of_false hnot hright

/-- Below the truncation depth, the `n`th power of a Boolean generator's
jet agrees coefficientwise in prefix sum with its untruncated frontier
power; the discarded tail is divisible by `X^(2^r)`. -/
theorem booleanGenerator_jet_power_prefix {k l r n : ℕ} (i : Fin k) :
    (∑ j ∈ Finset.range (2 ^ r),
        (jetPolynomial (k := k) (l := l) (r := r)
          ((booleanGenerator (k := k) (l := l) i) ^ n)).coeff j) =
      ∑ j ∈ Finset.range (2 ^ r),
        ((((1 + Polynomial.X) *
          Polynomial.C (booleanGenerator (k := k) (l := l) i)) ^ n).coeff j) := by
  rw [jetPolynomial_booleanGenerator_pow,
    jetSubstitution_booleanGenerator]
  exact prefixCoeffSum_pow_add_X_pow
    ((1 + Polynomial.X) *
      Polynomial.C (booleanGenerator (k := k) (l := l) i))
    (Polynomial.C ((booleanGenerator (k := k) (l := l) i) ^ (2 ^ r))
      : Polynomial (Poly k l))
    (2 ^ r) n

end Full

-- Source module: JetNormalForm
noncomputable section
open scoped BigOperators

namespace Full

abbrev JExp (k : ℕ) := Fin k →₀ ℕ
abbrev JCoords (k l : ℕ) := JExp k →₀ Coeff l

def jDeg {k : ℕ} (d : JExp k) : ℕ := ∑ i, d i
def jVal {k : ℕ} (d : JExp k) : ℕ := ∑ i, d i / 2

def jetBasisFactor {k l : ℕ} (i : Fin k) (a : ℕ) : Poly k l :=
  booleanGenerator i ^ (a / 2) * MvPolynomial.X i ^ (a % 2)

def jetBasisElt {k l : ℕ} (d : JExp k) : Poly k l := ∏ i, jetBasisFactor i (d i)

def jetRebuild {k l : ℕ} : JCoords k l →ₗ[Coeff l] Poly k l :=
  Finsupp.linearCombination (Coeff l) jetBasisElt

private def topBox {k l : ℕ} (d : JExp k) (p : Poly k l) : Prop :=
  p.coeff d = 1 ∧ ∀ e ∈ p.support, e ≤ d

private theorem topBox_monomial {k l : ℕ} (d : JExp k) :
    topBox d (MvPolynomial.monomial d (1 : Coeff l)) := by
  classical
  constructor
  · simp [MvPolynomial.coeff_monomial]
  · intro e he
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
    exact le_of_eq he

private theorem topBox_mul {k l : ℕ} {d f : JExp k} {p q : Poly k l}
    (hp : topBox d p) (hq : topBox f q) : topBox (d + f) (p * q) := by
  classical
  constructor
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d,f)]
    · rw [hp.1, hq.1, one_mul]
    · intro z hz hne
      by_cases ha : p.coeff z.1 = 0
      · simp [ha]
      by_cases hb : q.coeff z.2 = 0
      · simp [hb]
      have h1 := hp.2 _ (MvPolynomial.mem_support_iff.mpr ha)
      have h2 := hq.2 _ (MvPolynomial.mem_support_iff.mpr hb)
      have hs := Finset.mem_antidiagonal.mp hz
      exfalso
      apply hne
      apply Prod.ext <;> ext i
      all_goals
        have h1i : z.1 i ≤ d i := h1 i
        have h2i : z.2 i ≤ f i := h2 i
        have hsi : z.1 i + z.2 i = d i + f i := congrArg (fun m : JExp k => m i) hs
        first | change z.1 i = d i | change z.2 i = f i
        omega
    · intro h
      exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  · intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    exact add_le_add (hp.2 _ ha) (hq.2 _ hb)

private lemma topBox_one {k l : ℕ} : topBox (0 : JExp k) (1 : Poly k l) := by
  simpa [MvPolynomial.monomial_zero'] using topBox_monomial (l := l) (0 : JExp k)

private theorem topBox_X {k l : ℕ} (i : Fin k) :
    topBox (Finsupp.single i 1) (MvPolynomial.X i : Poly k l) := topBox_monomial _

private theorem topBox_B {k l : ℕ} (i : Fin k) :
    topBox (Finsupp.single i 2) (booleanGenerator (l := l) i) := by
  classical
  let a : JExp k := Finsupp.single i 2
  let b : JExp k := Finsupp.single i 1
  have hab : b ≠ a := by
    intro h
    have h' := congrArg (fun e : JExp k => e i) h
    simp [a,b] at h'
  have hz : booleanGenerator (l := l) i = MvPolynomial.monomial a 1 + MvPolynomial.monomial b 1 := by
    rw [booleanGenerator, MvPolynomial.X_pow_eq_monomial]; rfl
  rw [hz]
  constructor
  · change MvPolynomial.coeff a _ = 1
    simp [MvPolynomial.coeff_monomial, hab]
  · intro e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with he | he
    · exact (topBox_monomial a).2 _ he
    · exact ((topBox_monomial b).2 _ he).trans (Finsupp.single_le_single.mpr (by decide))

private theorem factor_step {k l : ℕ} (i : Fin k) (m : ℕ) :
    jetBasisFactor (l := l) i (m + 2) = booleanGenerator i * jetBasisFactor i m := by
  have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
  have hmod : (m + 2) % 2 = m % 2 := by omega
  rw [jetBasisFactor, hdiv, hmod, pow_succ, jetBasisFactor]
  ring

private theorem factor_top {k l : ℕ} (i : Fin k) : ∀ m : ℕ,
    topBox (Finsupp.single i m) (jetBasisFactor (l := l) i m)
  | 0 => by simpa [jetBasisFactor] using (topBox_one (k := k) (l := l))
  | 1 => by simpa [jetBasisFactor] using (topBox_X (l := l) i)
  | m+2 => by
    rw [factor_step]
    have hsingle : Finsupp.single i (m+2) = Finsupp.single i 2 + Finsupp.single i m := by
      rw [← Finsupp.single_add, Nat.add_comm]
    rw [hsingle]
    exact topBox_mul (topBox_B i) (factor_top i m)

private theorem basis_top {k l : ℕ} (d : JExp k) : topBox d (jetBasisElt (l := l) d) := by
  classical
  have hh (s : Finset (Fin k)) : topBox (∑ i ∈ s, Finsupp.single i (d i))
      (∏ i ∈ s, jetBasisFactor (l := l) i (d i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (topBox_one (k := k) (l := l))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact topBox_mul (factor_top i _) ih
  have he : (∑ i : Fin k, Finsupp.single i (d i)) = d := by
    ext j
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have h := hh Finset.univ
  rwa [he] at h

theorem jDeg_asSum {k : ℕ} (d : JExp k) : jDeg d = d.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem jDeg_le {k : ℕ} {a b : JExp k} (h : a ≤ b) : jDeg a ≤ jDeg b :=
  Finset.sum_le_sum (fun i _ => h i)

private theorem jDeg_lt {k : ℕ} {a b : JExp k} (h : a ≤ b) (hne : a ≠ b) : jDeg a < jDeg b := by
  have he : ∃ i, a i < b i := by
    by_contra! hc
    exact hne (le_antisymm h hc)
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩

theorem jetBasis_degree {k l : ℕ} (d : JExp k) :
    (jetBasisElt (l := l) d).totalDegree ≤ jDeg d := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  rw [← jDeg_asSum]
  exact jDeg_le ((basis_top d).2 _ he)

@[simp] theorem jetBasis_single_two {k l : ℕ} (d : JExp k) (i : Fin k) :
    jetBasisElt (l := l) (d + Finsupp.single i 2) = booleanGenerator i * jetBasisElt d := by
  classical
  rw [jetBasisElt, jetBasisElt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => jetBasisFactor (l := l) j (d j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, jetBasisFactor (l := l) j ((d + Finsupp.single i 2 : JExp k) j)) =
      ∏ j ∈ Finset.univ.erase i, jetBasisFactor j (d j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simp [Finsupp.add_apply, hji]
  rw [he]
  simp [Finsupp.add_apply, factor_step, mul_assoc]

theorem jetRebuild_surj {k l : ℕ} : Function.Surjective (jetRebuild (k := k) (l := l)) := by
  classical
  let φ := jetRebuild (k := k) (l := l)
  have hmono (m : ℕ) : ∀ d : JExp k, jDeg d = m → MvPolynomial.monomial d (1 : Coeff l) ∈ LinearMap.range φ := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd
      let r : Poly k l := jetBasisElt d - MvPolynomial.monomial d 1
      have hr : ∀ e ∈ r.support, e ≤ d ∧ e ≠ d := by
        intro e he
        by_cases h : e = d
        · subst e
          have hne := MvPolynomial.mem_support_iff.mp he
          change MvPolynomial.coeff d (jetBasisElt d - MvPolynomial.monomial d 1) ≠ (0 : Coeff l) at hne
          simp [MvPolynomial.coeff_monomial, (basis_top (l := l) d).1] at hne
        · refine ⟨?_, h⟩
          have hc : (jetBasisElt (l := l) d).coeff e ≠ 0 := by
            have hne := MvPolynomial.mem_support_iff.mp he
            simpa [r, MvPolynomial.coeff_monomial, Ne.symm h] using hne
          exact (basis_top d).2 _ (MvPolynomial.mem_support_iff.mpr hc)
      have hR : r ∈ LinearMap.range φ := by
        rw [MvPolynomial.as_sum r]
        apply Submodule.sum_mem
        intro e he
        have hlt := (jDeg_lt (hr e he).1 (hr e he).2).trans_eq hd
        have hh := (LinearMap.range φ).smul_mem (r.coeff e) (ih _ hlt e rfl)
        simpa [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial] using hh
      have hbase : jetBasisElt (l := l) d ∈ LinearMap.range φ := by
        exact ⟨Finsupp.single d 1, by simp [φ, jetRebuild]⟩
      have hs := (LinearMap.range φ).sub_mem hbase hR
      simpa [r] using hs
  intro p
  change p ∈ LinearMap.range φ
  rw [MvPolynomial.as_sum p]
  apply Submodule.sum_mem
  intro e _
  have hh := (LinearMap.range φ).smul_mem (p.coeff e) (hmono _ e rfl)
  simpa [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial] using hh

private theorem rebuild_top {k l : ℕ} (c : JCoords k l) {e : JExp k} (he : e ∈ c.support)
    (hmax : ∀ b ∈ c.support, jDeg b ≤ jDeg e) : (jetRebuild c).coeff e = c e := by
  classical
  rw [jetRebuild, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum,
    Finset.sum_eq_single e]
  · simp [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, (basis_top (l := l) e).1]
  · intro b hb hbe
    have hk : (jetBasisElt (l := l) b).coeff e = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro h
      have hlt := jDeg_lt ((basis_top b).2 e h) hbe.symm
      exact (Nat.not_lt_of_ge (hmax b hb)) hlt
    simp [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, hk]
  · simp [he]

theorem jetRebuild_degree {k l : ℕ} (c : JCoords k l) {e : JExp k} (he : e ∈ c.support) :
    jDeg e ≤ (jetRebuild c).totalDegree := by
  classical
  obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup c.support ⟨e, he⟩ jDeg
  have hmax (q : JExp k) (hq : q ∈ c.support) : jDeg q ≤ jDeg b := by
    rw [← hsup]
    exact Finset.le_sup (f := jDeg) hq
  have hc : (jetRebuild c).coeff b ≠ 0 := by
    rw [rebuild_top c hb hmax]
    exact Finsupp.mem_support_iff.mp hb
  exact (hmax e he).trans ((jDeg_asSum b).le.trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)))

theorem jetRebuild_inj {k l : ℕ} : Function.Injective (jetRebuild (k := k) (l := l)) := by
  classical
  intro c d hh
  by_contra h
  have hne : (c-d).support.Nonempty := by simpa using sub_ne_zero.mpr h
  obtain ⟨e, he, hs⟩ := Finset.exists_mem_eq_sup _ hne jDeg
  have he' := rebuild_top (c-d) he (fun b hb => hs ▸ Finset.le_sup (f := jDeg) hb)
  rw [map_sub, hh, sub_self, MvPolynomial.coeff_zero] at he'
  exact Finsupp.mem_support_iff.mp he he'.symm

end Full

-- Source module: JetIdealSplit
noncomputable section
open scoped BigOperators Pointwise

namespace Full

private theorem jDeg_shift {k : ℕ} (e : JExp k) (i : Fin k) :
    jDeg (e + Finsupp.single i 2) = jDeg e + 2 := by
  simp [jDeg, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

private theorem jVal_shift {k : ℕ} (e : JExp k) (i : Fin k) :
    jVal (e + Finsupp.single i 2) = jVal e + 1 := by
  classical
  have ht (j : Fin k) : ((e + Finsupp.single i 2 : JExp k) j) / 2 = e j / 2 + (if j = i then 1 else 0) := by
    by_cases h : j = i
    · subst j
      simp [Finsupp.add_apply]
    · simp [Finsupp.add_apply, h]
  unfold jVal
  simp only [ht, Finset.sum_add_distrib]
  simp

private def HasJetRep {k l : ℕ} (a : ℕ) (p : Poly k l) : Prop :=
  ∃ c : JCoords k l, jetRebuild c = p ∧ ∀ e ∈ c.support, a ≤ jVal e

private theorem jetRep_zero {k l a : ℕ} : HasJetRep a (0 : Poly k l) :=
  ⟨0, map_zero _, by simp⟩

private theorem jetRep_add {k l a : ℕ} {p q : Poly k l} (hp : HasJetRep a p) (hq : HasJetRep a q) :
    HasJetRep a (p+q) := by
  obtain ⟨c, hc, hv⟩ := hp
  obtain ⟨d, hd, hw⟩ := hq
  refine ⟨c+d, by rw [map_add, hc, hd], ?_⟩
  intro e he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
  · exact hv e h
  · exact hw e h

private theorem jetRep_mulB {k l a : ℕ} {p : Poly k l} (i : Fin k) (hp : HasJetRep a p) :
    HasJetRep (a+1) (booleanGenerator i * p) := by
  classical
  obtain ⟨c,rfl,hv⟩ := hp
  let d : JCoords k l := ∑ e ∈ c.support, Finsupp.single (e + Finsupp.single i 2) (c e)
  refine ⟨d, ?_, ?_⟩
  · rw [show d = ∑ e ∈ c.support, Finsupp.single (e + Finsupp.single i 2) (c e) from rfl, map_sum]
    have hs (e : JExp k) : jetRebuild (Finsupp.single (e + Finsupp.single i 2) (c e)) =
        MvPolynomial.C (c e) * (booleanGenerator i * jetBasisElt e) := by
      rw [jetRebuild, Finsupp.linearCombination_single, jetBasis_single_two, MvPolynomial.smul_eq_C_mul]
    simp only [hs]
    rw [jetRebuild, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
    simp only [MvPolynomial.smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · intro e he
    by_contra! ht
    apply (Finsupp.mem_support_iff.mp he)
    change (∑ b ∈ c.support, Finsupp.single (b + Finsupp.single i 2) (c b) : JCoords k l) e = 0
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : e ≠ b + Finsupp.single i 2 := by
      intro h
      rw [h, jVal_shift] at ht
      have h' := hv b hb
      omega
    simp [Finsupp.single_apply, hne, Ne.symm hne]

private def jetPowerSet (k l : ℕ) : ℕ → Set (Poly k l)
  | 0 => {1}
  | a+1 => Set.range (booleanGenerator (k := k) (l := l)) * jetPowerSet k l a

private theorem jetPowerSet_span (k l a : ℕ) : booleanIdeal k l ^ a = Ideal.span (jetPowerSet k l a) := by
  induction a with
  | zero => simp [jetPowerSet]
  | succ a ih =>
    rw [pow_succ', ih, booleanIdeal, jetPowerSet, Ideal.span_mul_span']

private theorem jetRep_word {k l : ℕ} (a : ℕ) {u : Poly k l} (hu : u ∈ jetPowerSet k l a)
    (w : Poly k l) : HasJetRep a (w*u) := by
  induction a generalizing u with
  | zero =>
    have h : u = 1 := Set.mem_singleton_iff.mp hu
    subst u
    rw [mul_one]
    obtain ⟨c,hc⟩ := jetRebuild_surj w
    exact ⟨c,hc,fun _ _ => Nat.zero_le _⟩
  | succ a ih =>
    obtain ⟨v, ⟨i, rfl⟩, u', hu', rfl⟩ := Set.mem_mul.mp hu
    rw [mul_left_comm w]
    exact jetRep_mulB i (ih hu')

theorem jet_coords_of_ideal_power {k l a : ℕ} {p : Poly k l} (hp : p ∈ booleanIdeal k l ^ a) :
    ∃ c : JCoords k l, jetRebuild c = p ∧ ∀ e ∈ c.support, a ≤ jVal e ∧ jDeg e ≤ p.totalDegree := by
  rw [jetPowerSet_span] at hp
  have hrep : ∀ w : Poly k l, HasJetRep a (w*p) := by
    induction hp using Submodule.span_induction with
    | mem z hz => exact jetRep_word a hz
    | zero => intro w; simpa using (jetRep_zero (k := k) (l := l) (a := a))
    | add x y _ _ hx hy => intro w; rw [mul_add]; exact jetRep_add (hx w) (hy w)
    | smul b z _ hz =>
      intro w
      change HasJetRep a (w * (b*z))
      rw [← mul_assoc]
      exact hz (w*b)
  obtain ⟨c,hc,hv⟩ : HasJetRep a p := by simpa using hrep 1
  exact ⟨c,hc,fun e he => ⟨hv e he, hc ▸ jetRebuild_degree c he⟩⟩

def genWord {k l : ℕ} (L : List (Fin k)) : Poly k l := (L.map booleanGenerator).prod

theorem strip_jet_generators {k l : ℕ} (a : ℕ) (e : JExp k) (h : a ≤ jVal e) :
    ∃ (L : List (Fin k)) (b : JExp k), L.length = a ∧
      jetBasisElt (l := l) e = genWord L * jetBasisElt b ∧ jDeg b + 2*a = jDeg e := by
  classical
  induction a generalizing e with
  | zero => exact ⟨[],e,rfl,by simp [genWord],by omega⟩
  | succ a ih =>
    have hp : ∃ i : Fin k, 2 ≤ e i := by
      by_contra! he
      have hz : jVal e = 0 := Finset.sum_eq_zero (fun i _ => Nat.div_eq_of_lt (he i))
      omega
    obtain ⟨i, hi⟩ := hp
    let b := e - Finsupp.single i 2
    have he : b + Finsupp.single i 2 = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hv : jVal e = jVal b + 1 := he ▸ jVal_shift b i
    have hd : jDeg e = jDeg b + 2 := he ▸ jDeg_shift b i
    obtain ⟨L,q,hL,hq,hD⟩ := ih b (by omega)
    refine ⟨i::L,q,by simp [hL],?_,by omega⟩
    calc
      jetBasisElt e = booleanGenerator i * jetBasisElt b := he ▸ jetBasis_single_two b i
      _ = genWord (i::L) * jetBasisElt q := by rw [hq]; simp [genWord, mul_assoc]

end Full

-- Source module: JetPrefixExpansion
noncomputable section
open scoped BigOperators

namespace Full

/-- The coefficient contributed by choosing the unshifted variable, or one
of the retained Boolean-generator shifts, at a position in a word. -/
def jetWordChoice {k l r : ℕ} (i : Fin k) : Option (Fin r) → Polynomial (Poly k l)
  | none => Polynomial.C (MvPolynomial.X i)
  | some h => Polynomial.X ^ (2 ^ h.val) *
      Polynomial.C ((booleanGenerator i) ^ (2 ^ h.val))

/-- A choice function specifies one summand of the jet at every position of
an indexed variable word. -/
def jetWordChoiceTerm {k l r t : ℕ} (w : Fin t → Fin k)
    (α : Fin t → Option (Fin r)) : Polynomial (Poly k l) :=
  ∏ j : Fin t, jetWordChoice (w j) (α j)

/-- Exact finite distributive expansion of the jet of an indexed variable
word. The interface uses `w : Fin t → Fin k`; `none` selects the unshifted
variable and `some h` selects the shift indexed by `h`. -/
theorem jetWord_product_expansion {k l r t : ℕ} (w : Fin t → Fin k) :
    (∏ j : Fin t, jetSubstitution (k := k) (l := l) (r := r) (w j)) =
      ∑ α : Fin t → Option (Fin r), jetWordChoiceTerm (l := l) w α := by
  classical
  unfold jetWordChoiceTerm
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.sum_option]
  rfl

end Full

-- Source module: JetResidualForm
noncomputable section
open scoped BigOperators

namespace Full

def cubeScalar {k l : ℕ} : F2 →+* Poly k l := MvPolynomial.C.comp MvPolynomial.C

def lowScalar (a r s : ℕ) : F2 :=
  if s < 2^r then (Nat.choose (a-1) (2^r-1-s) : F2) else 0

def scanPrefix {R : Type*} [Semiring R] (N : ℕ) (p : Polynomial R) : R :=
  ∑ j ∈ Finset.range N, p.coeff j

private theorem scan_drop_tail {R : Type*} [CommRing R] (N : ℕ) (p q : Polynomial R) :
    scanPrefix N (p + Polynomial.X^N * q) = scanPrefix N p := by
  unfold scanPrefix
  rw [mul_comm (Polynomial.X^N) q]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Polynomial.coeff_mul_X_pow', Nat.not_le.mpr (Finset.mem_range.mp hj)]

private theorem scan_C_mul {R : Type*} [CommRing R] (N : ℕ) (c : R) (p : Polynomial R) :
    scanPrefix N (Polynomial.C c * p) = c * scanPrefix N p := by
  simp [scanPrefix, Polynomial.coeff_C_mul, Finset.mul_sum]

private theorem scan_sum {R ι : Type*} [CommRing R] (N : ℕ) (s : Finset ι) (p : ι → Polynomial R) :
    scanPrefix N (∑ i ∈ s, p i) = ∑ i ∈ s, scanPrefix N (p i) := by
  simp only [scanPrefix, Polynomial.finsetSum_coeff]
  exact Finset.sum_comm

private theorem scan_scalar {k l : ℕ} (a r s : ℕ) (ha : 0 < a) :
    scanPrefix (2^r) (((1+Polynomial.X : Polynomial (Poly k l))^a)*Polynomial.X^s) = cubeScalar (lowScalar a r s) := by
  classical
  by_cases hs : s < 2^r
  · let p : Polynomial F2 := (1+Polynomial.X)^a * Polynomial.X^s
    have hmap : Polynomial.map (cubeScalar (k := k) (l := l)) p =
        ((1+Polynomial.X)^a)*Polynomial.X^s := by simp [p, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    rw [← hmap]
    simp only [scanPrefix, Polynomial.coeff_map, ← map_sum]
    apply congrArg cubeScalar
    exact (prefixCoeffSum_one_add_X_pow_mul_X_pow a r s ha hs).trans (by simp [lowScalar, hs])
  · rw [lowScalar, if_neg hs, map_zero]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_mul_X_pow']
    have hnot : ¬s ≤ j := by have := Finset.mem_range.mp hj; omega
    simp [hnot]

def jetChoicePow {r : ℕ} : Option (Fin r) → ℕ
  | none => 0
  | some h => 2^h.val

def jetChoiceBase {k l r : ℕ} (i : Fin k) : Option (Fin r) → Poly k l
  | none => MvPolynomial.X i
  | some h => booleanGenerator i ^ (2^h.val)

def jetChoiceSum {t r : ℕ} (α : Fin t → Option (Fin r)) : ℕ := ∑ j, jetChoicePow (α j)

def jetChoiceProduct {k l r t : ℕ} (w : Fin t → Fin k) (α : Fin t → Option (Fin r)) : Poly k l :=
  ∏ j, jetChoiceBase (w j) (α j)

def variableWord {k l t : ℕ} (w : Fin t → Fin k) : Poly k l := ∏ j, MvPolynomial.X (w j)

private theorem choice_term_normal {k l r t : ℕ} (w : Fin t → Fin k) (α : Fin t → Option (Fin r)) :
    jetWordChoiceTerm (l := l) w α = Polynomial.X ^ jetChoiceSum α * Polynomial.C (jetChoiceProduct w α) := by
  classical
  have hf (j : Fin t) : jetWordChoice (l := l) (w j) (α j) =
      Polynomial.X ^ jetChoicePow (α j) * Polynomial.C (jetChoiceBase (w j) (α j)) := by
    cases hv : α j with
    | none => simp [jetWordChoice, jetChoicePow, jetChoiceBase]
    | some h => rfl
  simp only [jetWordChoiceTerm, hf, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← map_prod, jetChoiceSum, jetChoiceProduct]

private theorem word_jet {k l r t : ℕ} (w : Fin t → Fin k) :
    jetPolynomial (l := l) (r := r) (variableWord w) = ∑ α : Fin t → Option (Fin r), jetWordChoiceTerm w α := by
  rw [← jetWord_product_expansion]
  change MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (jetSubstitution (l := l) (r := r))
      (∏ j, MvPolynomial.X (w j)) = _
  simp

private theorem gen_jet {k l r : ℕ} (g : List (Fin k)) : ∃ tail : Polynomial (Poly k l),
    jetPolynomial (r := r) (genWord g) = (1+Polynomial.X)^g.length * Polynomial.C (genWord g) +
      Polynomial.X^(2^r)*tail := by
  induction g with
  | nil => exact ⟨0, by simp [genWord, jetPolynomial]⟩
  | cons i g ih =>
    obtain ⟨u, hu⟩ := ih
    have h1 : genWord (l := l) (i::g) = booleanGenerator i * genWord g := rfl
    rw [h1, jetPolynomial_mul, hu, jetPolynomial_booleanGenerator, jetSubstitution_booleanGenerator,
      List.length_cons, pow_succ, map_mul]
    refine ⟨(1+Polynomial.X)*Polynomial.C (booleanGenerator i)*u +
      Polynomial.C ((booleanGenerator i)^(2^r)) *
        ((1+Polynomial.X)^g.length * Polynomial.C (genWord g) + Polynomial.X^(2^r)*u), ?_⟩
    ring

theorem residual_word_formula {k l r t : ℕ} (g : List (Fin k)) (hg : 0 < g.length) (w : Fin t → Fin k) :
    frobeniusJetResidual (l := l) (r := r) (genWord g * variableWord w) =
      ∑ α : Fin t → Option (Fin r), (genWord g * jetChoiceProduct w α) * cubeScalar (lowScalar g.length r (jetChoiceSum α)) := by
  classical
  obtain ⟨u, hu⟩ := gen_jet (l := l) (r := r) g
  let S := ∑ α : Fin t → Option (Fin r), jetWordChoiceTerm (l := l) w α
  let A : Polynomial (Poly k l) := (1+Polynomial.X)^g.length * Polynomial.C (genWord g)
  change scanPrefix (2^r) (jetPolynomial (r := r) (genWord g * variableWord w)) = _
  rw [jetPolynomial_mul, hu, word_jet]
  change scanPrefix (2^r) ((A + Polynomial.X^(2^r)*u)*S) = _
  rw [add_mul, mul_assoc (Polynomial.X^(2^r)), scan_drop_tail]
  dsimp only [S]
  rw [Finset.mul_sum, scan_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [choice_term_normal]
  have hre : A * (Polynomial.X ^ jetChoiceSum α * Polynomial.C (jetChoiceProduct w α)) =
      Polynomial.C (genWord g * jetChoiceProduct w α) * ((1+Polynomial.X)^g.length * Polynomial.X^jetChoiceSum α) := by
    simp only [A, map_mul]; ring
  rw [hre, scan_C_mul, scan_scalar _ _ _ hg]

theorem residual_C_mul {k l r : ℕ} (c : Coeff l) (p : Poly k l) :
    frobeniusJetResidual (r := r) (MvPolynomial.C c*p) = MvPolynomial.C c * frobeniusJetResidual (r := r) p := by
  change scanPrefix _ (jetPolynomial _ ) = _
  rw [jetPolynomial_mul]
  have hc : jetPolynomial (k := k) (l := l) (r := r) (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [jetPolynomial]
  rw [hc, scan_C_mul]
  rfl

theorem residual_sum {k l r : ℕ} {ι : Type*} (I : Finset ι) (v : ι → Poly k l) :
    frobeniusJetResidual (r := r) (∑ i ∈ I, v i) = ∑ i ∈ I, frobeniusJetResidual (r := r) (v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [frobeniusJetResidual, jetPolynomial]
  | @insert i I hi ih => simp [Finset.sum_insert hi, frobeniusJetResidual_add, ih]

end Full

-- Source module: JetBinaryDigits
open scoped BigOperators

namespace Full

/-- An odd binomial coefficient has no binary digit of its lower index above a
zero digit of its upper index.  This is the digitwise implication supplied by
Lucas' theorem, in the quotient/remainder form used by `Nat.testBit`. -/
theorem choose_odd_low_digits_le (n k r : ℕ)
    (hklt : k < 2 ^ r) (hodd : Nat.choose n k % 2 = 1) (i : ℕ) (hi : i < r) :
    k / 2 ^ i % 2 ≤ n / 2 ^ i % 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : Nat.choose n k ≡
      ∏ j ∈ Finset.range r, Nat.choose (n / 2 ^ j % 2) (k / 2 ^ j % 2)
      [MOD 2] := by
    rw [← Int.natCast_modEq_iff]
    simpa [Nat.div_eq_of_lt hklt] using
      (Choose.choose_modEq_choose_mul_prod_range_choose
        (n := n) (k := k) (p := 2) r)
  have hprod :
      (∏ j ∈ Finset.range r,
        Nat.choose (n / 2 ^ j % 2) (k / 2 ^ j % 2)) % 2 = 1 := by
    exact Eq.trans (Eq.symm hmod) hodd
  have hiMem : i ∈ Finset.range r := Finset.mem_range.mpr hi
  by_contra hle
  have hbad : Nat.choose (n / 2 ^ i % 2) (k / 2 ^ i % 2) = 0 := by
    exact Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)
  have hz :
      (∏ j ∈ Finset.range r,
        Nat.choose (n / 2 ^ j % 2) (k / 2 ^ j % 2)) = 0 := by
    apply Finset.prod_eq_zero hiMem
    exact hbad
  rw [hz] at hprod
  norm_num at hprod

/-- If every low digit of the lower index is contained in the corresponding
upper digit, Lucas' theorem makes the binomial coefficient odd. -/
theorem choose_odd_of_low_digits_le (n k r : ℕ)
    (hklt : k < 2 ^ r)
    (hdigits : ∀ i < r, k / 2 ^ i % 2 ≤ n / 2 ^ i % 2) :
    Nat.choose n k % 2 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : Nat.choose n k ≡
      ∏ j ∈ Finset.range r, Nat.choose (n / 2 ^ j % 2) (k / 2 ^ j % 2)
      [MOD 2] := by
    rw [← Int.natCast_modEq_iff]
    simpa [Nat.div_eq_of_lt hklt] using
      (Choose.choose_modEq_choose_mul_prod_range_choose
        (n := n) (k := k) (p := 2) r)
  have hprod :
      (∏ j ∈ Finset.range r,
        Nat.choose (n / 2 ^ j % 2) (k / 2 ^ j % 2)) % 2 = 1 := by
    rw [lucasFactors_bitIndicators]
    have hEq :
        (∏ j ∈ Finset.range r,
          if k / 2 ^ j % 2 ≤ n / 2 ^ j % 2 then 1 else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hd := hdigits i (Finset.mem_range.mp hi)
      simp [hd]
    rw [hEq]
  exact Eq.trans hmod hprod

end Full

-- Source module: JetBitBudget
noncomputable section
open scoped BigOperators

namespace Full

private theorem hamming_succ (n : ℕ) : (n+1).bitIndices.length ≤ n.bitIndices.length + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n/2
    by_cases hz : n%2 = 0
    · have hn : n = 2*m := by dsimp [m]; omega
      rw [hn, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul]
      simp
    · have hn : n = 2*m+1 := by dsimp [m]; omega
      have hm : m < n := by dsimp [m]; omega
      have h' := ih m hm
      rw [hn, show 2*m+1+1 = 2*(m+1) by omega, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one]
      simp only [List.length_map, List.length_cons]
      omega

private theorem hamming_plus_pow (p n : ℕ) : (n+2^p).bitIndices.length ≤ n.bitIndices.length+1 := by
  induction p generalizing n with
  | zero => simpa using hamming_succ n
  | succ p ih =>
    let m := n/2
    have hh := ih m
    rw [pow_succ]
    by_cases hz : n%2 = 0
    · have hn : n = 2*m := by dsimp [m]; omega
      rw [hn, show 2*m+2^p*2 = 2*(m+2^p) by omega, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul]
      simpa using hh
    · have hn : n = 2*m+1 := by dsimp [m]; omega
      rw [hn, show 2*m+1+2^p*2 = 2*(m+2^p)+1 by omega, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul_add_one]
      simp only [List.length_map, List.length_cons]
      omega

private theorem choice_hamming {r t : ℕ} (α : Fin t → Option (Fin r)) : (jetChoiceSum α).bitIndices.length ≤ t := by
  induction t with
  | zero => simp [jetChoiceSum]
  | succ t ih =>
    let γ : Fin t → Option (Fin r) := fun j => α j.castSucc
    have h := ih γ
    have he : jetChoiceSum α = jetChoiceSum γ + jetChoicePow (α (Fin.last t)) := Fin.sum_univ_castSucc _
    rw [he]
    cases hv : α (Fin.last t) with
    | none => simpa [jetChoicePow] using h.trans (Nat.le_succ _)
    | some b => exact (hamming_plus_pow b.val (jetChoiceSum γ)).trans (Nat.succ_le_succ h)

def missingSet (a r : ℕ) : Finset (Fin r) := Finset.univ.filter fun h => (a-1).testBit h.val = false

@[simp] theorem missing_card (a r : ℕ) : (missingSet a r).card = lowZeroCount a r := rfl

def missingEnum (a r : ℕ) (j : Fin (lowZeroCount a r)) : Fin r :=
  ((missingSet a r).orderIsoOfFin (missing_card a r) j).val

private theorem missingEnum_inj (a r : ℕ) : Function.Injective (missingEnum a r) :=
  Subtype.val_injective.comp (missingSet a r |>.orderIsoOfFin (missing_card a r)).injective

private theorem missingEnum_image (a r : ℕ) : Finset.univ.image (missingEnum a r) = missingSet a r := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ((missingSet a r).orderIsoOfFin (missing_card a r) j).property
  · intro hi
    obtain ⟨j,hj⟩ := ((missingSet a r).orderIsoOfFin (missing_card a r)).surjective ⟨i,hi⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩

private theorem bit_iff_mod (n i : ℕ) : n.testBit i = true ↔ n/2^i%2 = 1 := by
  simp [Nat.testBit_eq_decide_div_mod_eq]

private theorem complement_digit {r s : ℕ} (hs : s < 2^r) (i : Fin r) :
    (2^r-1-s).testBit i.val = !(s.testBit i.val) := by
  rw [show 2^r-1-s = 2^r-(s+1) by omega, Nat.testBit_two_pow_sub_succ hs]
  simp [i.isLt]

private theorem odd_of_nonzero {z : ℕ} (h : (z : F2) ≠ 0) : z % 2 = 1 := by
  have hmod : z % 2 ≠ 0 := by
    intro hzero
    apply h
    exact (ZMod.natCast_eq_zero_iff z 2).mpr (Nat.dvd_of_mod_eq_zero hzero)
  omega

private theorem cast_eq_one_of_odd {z : ℕ} (h : z%2 = 1) : (z : F2) = 1 := by
  have hh := ZMod.natCast_mod z 2
  rw [h] at hh
  simpa using hh.symm

theorem choice_lowScalar_zero {a r t : ℕ} (ht : t < lowZeroCount a r) (α : Fin t → Option (Fin r)) :
    lowScalar a r (jetChoiceSum α) = 0 := by
  classical
  let s := jetChoiceSum α
  by_contra h
  by_cases hs : s < 2^r
  · have hcast : ((Nat.choose (a-1) (2^r-1-s) : ℕ) : F2) ≠ 0 := by simpa [s, lowScalar, hs] using h
    have hk : 2^r-1-s < 2^r := by have := Nat.two_pow_pos r; omega
    have hodd := odd_of_nonzero hcast
    let U := (missingSet a r).image Fin.val
    have hsub : U ⊆ s.bitIndices.toFinset := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hfalse := (Finset.mem_filter.mp hi).2
      apply List.mem_toFinset.mpr
      apply Nat.mem_bitIndices.mpr
      cases hbit : s.testBit i.val with
      | true => rfl
      | false =>
        have htrue : (2^r-1-s).testBit i.val = true := by rw [complement_digit hs, hbit]; rfl
        have hle := choose_odd_low_digits_le (a-1) (2^r-1-s) r hk hodd i.val i.isLt
        have hlow := (bit_iff_mod _ _).mp htrue
        have hnot : (a-1)/2^i.val%2 ≠ 1 := fun hv => Bool.noConfusion (hfalse.symm.trans ((bit_iff_mod _ _).mpr hv))
        have hmod := Nat.mod_lt ((a-1)/2^i.val) (by decide : 0 < 2)
        omega
    have hc : U.card = lowZeroCount a r := by
      rw [show U = (missingSet a r).image Fin.val from rfl, Finset.card_image_of_injective _ Fin.val_injective, missing_card]
    have hb := Finset.card_le_card hsub
    rw [hc, List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hb
    exact (Nat.not_lt_of_ge (hb.trans (choice_hamming α))) ht
  · exact h (by change lowScalar a r s = 0; simp [lowScalar, hs])

def missingChoice (a r : ℕ) : Fin (lowZeroCount a r) → Option (Fin r) := fun i => some (missingEnum a r i)

private theorem powers_range (r : ℕ) : (∑ j ∈ Finset.range r, 2^j) + 1 = 2^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem missingScalar_one (a r : ℕ) : lowScalar a r (jetChoiceSum (missingChoice a r)) = 1 := by
  classical
  let s := jetChoiceSum (missingChoice a r)
  let U := (missingSet a r).image Fin.val
  have he : s = ∑ h ∈ U, 2^h := by
    unfold s jetChoiceSum missingChoice U
    rw [Finset.sum_image Fin.val_injective.injOn, ← missingEnum_image a r, Finset.sum_image (missingEnum_inj a r).injOn]
    rfl
  have hb : s.bitIndices.toFinset = U := by rw [he, Finset.toFinset_bitIndices_sum_two_pow]
  have hsub : U ⊆ Finset.range r := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr i.isLt
  have hr := powers_range r
  have hs : s < 2^r := by
    have hle : s ≤ ∑ j ∈ Finset.range r, 2^j := he ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    omega
  rw [show jetChoiceSum (missingChoice a r) = s from rfl, lowScalar, if_pos hs]
  apply cast_eq_one_of_odd
  apply choose_odd_of_low_digits_le _ _ r (by have := Nat.two_pow_pos r; omega)
  intro j hj
  let i : Fin r := ⟨j,hj⟩
  by_cases hz : (a-1).testBit j = false
  · have hmis : i ∈ missingSet a r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have hjU : j ∈ U := Finset.mem_image.mpr ⟨i,hmis,rfl⟩
    have hjS : s.testBit j = true := Nat.mem_bitIndices.mp (List.mem_toFinset.mp (hb ▸ hjU))
    have hno : (2^r-1-s).testBit j = false := (complement_digit hs i).trans (by rw [show s.testBit i.val = true from hjS]; rfl)
    have hneq : (2^r-1-s)/2^j%2 ≠ 1 := fun h => Bool.noConfusion (hno.symm.trans ((bit_iff_mod _ _).mpr h))
    omega
  · have hyes : (a-1).testBit j = true := by cases hb' : (a-1).testBit j <;> simp_all
    have hone := (bit_iff_mod _ _).mp hyes
    omega

end Full

-- Source module: JetCutoffUpper
noncomputable section
open scoped BigOperators

namespace Full

private def expWord {k : ℕ} (d : JExp k) : List (Fin k) :=
  (Finset.univ.toList : List (Fin k)).flatMap fun i => List.replicate (d i) i

private theorem expWord_len {k : ℕ} (d : JExp k) : (expWord d).length = jDeg d := by
  simp [expWord, List.length_flatMap, jDeg, Finset.sum_map_toList, List.map_map, Function.comp_def]

private theorem word_monomial {k l : ℕ} (d : JExp k) :
    variableWord (l := l) (expWord d).get = MvPolynomial.monomial d 1 := by
  classical
  change (∏ i, (MvPolynomial.X ((expWord d).get i) : Poly k l)) = _
  rw [← Fin.prod_ofFn]
  have hh : List.ofFn (fun i => (MvPolynomial.X ((expWord d).get i) : Poly k l)) =
      (expWord d).map MvPolynomial.X := by
        calc
          _ = (List.ofFn (expWord d).get).map MvPolynomial.X := (List.map_ofFn ..).symm
          _ = _ := by rw [List.ofFn_get]
  rw [hh]
  have hProd (L : List (Fin k)) :
      ((L.flatMap (fun i => List.replicate (d i) i)).map (fun j => (MvPolynomial.X j : Poly k l))).prod =
      (L.map (fun i => (MvPolynomial.X i : Poly k l) ^ d i)).prod := by
    induction L with
    | nil => rfl
    | cons i L ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate]
  rw [expWord, hProd, Finset.prod_map_toList]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp

private theorem residual_bounded_coef {k l a r t : ℕ} (g : List (Fin k)) (hg : g.length = a)
    (ha : 0 < a) (w : Fin t → Fin k) (hw : t < lowZeroCount a r) :
    frobeniusJetResidual (l := l) (r := r) (genWord g * variableWord w) = 0 := by
  rw [residual_word_formula g (by omega) w]
  apply Finset.sum_eq_zero
  intro α _
  rw [hg, choice_lowScalar_zero hw, map_zero, mul_zero]

private theorem residual_bounded_polynomial {k l a r t : ℕ} (g : List (Fin k)) (hg : g.length = a)
    (ha : 0 < a) (b : Poly k l) (hd : b.totalDegree ≤ t) (ht : t < lowZeroCount a r) :
    frobeniusJetResidual (r := r) (genWord g * b) = 0 := by
  classical
  calc
    _ = frobeniusJetResidual (r := r) (∑ d ∈ b.support, genWord g * MvPolynomial.monomial d (b.coeff d)) := by
      congr 1
      rw [← Finset.mul_sum, ← MvPolynomial.as_sum b]
    _ = _ := by
      rw [residual_sum]
      apply Finset.sum_eq_zero
      intro d hd'
      have hlength := (expWord_len d).trans_le ((jDeg_asSum d).le.trans (MvPolynomial.le_totalDegree hd'))
      have hzero := residual_bounded_coef (l := l) g hg ha (expWord d).get (hlength.trans_lt (hd.trans_lt ht))
      have hterm : genWord g * MvPolynomial.monomial d (b.coeff d) = MvPolynomial.C (b.coeff d) *
          (genWord g * variableWord (l := l) (expWord d).get) := by
        rw [word_monomial, mul_left_comm, MvPolynomial.C_mul_monomial, mul_one]
      rw [hterm, residual_C_mul, hzero, mul_zero]

theorem jet_cutoff_vanishing {k l a e r : ℕ} (ha : 1 ≤ a) (p : Poly k l)
    (hp : p ∈ booleanIdeal k l ^ a) (hd : p.totalDegree ≤ e) (hc : e-2*a < lowZeroCount a r) :
    frobeniusJetResidual (r := r) p = 0 := by
  classical
  obtain ⟨c,hc',hs⟩ := jet_coords_of_ideal_power hp
  conv_lhs => rw [← hc']
  rw [jetRebuild, Finsupp.linearCombination_apply, Finsupp.sum, residual_sum]
  apply Finset.sum_eq_zero
  intro d hd'
  obtain ⟨hv,hD⟩ := hs d hd'
  obtain ⟨g,b,hg,hval,hdeg⟩ := strip_jet_generators (l := l) a d hv
  rw [MvPolynomial.smul_eq_C_mul, residual_C_mul, hval,
    residual_bounded_polynomial g hg ha _ ((jetBasis_degree b).trans (by omega : jDeg b ≤ e-2*a)) hc, mul_zero]

end Full

-- Source module: JetSharpWitness
noncomputable section
open scoped BigOperators

namespace Full

private def positionCode {r : ℕ} : Option (Fin r) → ℕ
  | none => 1
  | some h => 2 ^ (h.val+1)

private theorem positionCode_injective {r : ℕ} : Function.Injective (positionCode (r := r)) := by
  intro h j he
  cases h with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change 1 = 2 ^ (j.val+1) at he
      have hlt := Nat.one_lt_two_pow (show j.val+1 ≠ 0 by omega)
      omega
  | some h =>
    cases j with
    | none =>
      change 2 ^ (h.val+1) = 1 at he
      have hlt := Nat.one_lt_two_pow (show h.val+1 ≠ 0 by omega)
      omega
    | some j =>
      change 2 ^ (h.val+1) = 2 ^ (j.val+1) at he
      have h' := (Nat.pow_right_injective (by decide : 1 < 2)) he
      exact congrArg some (Fin.ext (Nat.succ.inj h'))

private def witnessIndex {r t : ℕ} (a : ℕ) (α : Fin t → Option (Fin r)) : JExp (t+1) :=
  Finsupp.equivFunOnFinite.symm (Fin.cases (2*a) (fun j => positionCode (α j)))

private theorem witnessIndex_inj {r t : ℕ} (a : ℕ) : Function.Injective (witnessIndex (r := r) (t := t) a) := by
  intro α β h
  funext j
  apply positionCode_injective
  have hh := congrArg (fun d : JExp (t+1) => d j.succ) h
  simpa [witnessIndex] using hh

private theorem basisFactor_atChoice {r k l : ℕ} (j : Fin k) (b : Option (Fin r)) :
    jetBasisFactor (l := l) j (positionCode b) = jetChoiceBase j b := by
  cases b with
  | none => simp [positionCode, jetBasisFactor, jetChoiceBase]
  | some h =>
    have hd : 2 ^ (h.val+1) / 2 = 2 ^ h.val := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hm : 2 ^ (h.val+1) % 2 = 0 := by simp [pow_succ]
    simp [positionCode, jetBasisFactor, jetChoiceBase, hd, hm]

private theorem basis_witness_eq {l r t : ℕ} (a : ℕ) (α : Fin t → Option (Fin r)) :
    jetBasisElt (l := l) (witnessIndex a α) =
      genWord (List.replicate a (0 : Fin (t+1))) * jetChoiceProduct Fin.succ α := by
  rw [jetBasisElt, Fin.prod_univ_succ]
  have hz : witnessIndex a α 0 = 2*a := by simp [witnessIndex]
  have hr (j : Fin t) : witnessIndex a α j.succ = positionCode (α j) := by simp [witnessIndex]
  have hh : jetBasisFactor (l := l) (0 : Fin (t+1)) (2*a) = booleanGenerator 0 ^ a := by
    simp [jetBasisFactor, Nat.mul_comm 2 a]
  simp only [hz, hr, basisFactor_atChoice, hh, genWord, List.map_replicate, List.prod_replicate,
    jetChoiceProduct]

private def shiftCoeff {k l : ℕ} (z : F2) : Coeff l := MvPolynomial.C z

theorem residual_sharp_word {a r t : ℕ} (ha : 0 < a) (β : Fin t → Option (Fin r))
    (hβ : lowScalar a r (jetChoiceSum β) = 1) :
    frobeniusJetResidual (k := t+1) (l := 0) (r := r)
      (genWord (List.replicate a (0 : Fin (t+1))) * variableWord Fin.succ) ≠ 0 := by
  classical
  let g := List.replicate a (0 : Fin (t+1))
  let val (α : Fin t → Option (Fin r)) : Coeff 0 := MvPolynomial.C (lowScalar a r (jetChoiceSum α))
  let c : JCoords (t+1) 0 := ∑ α : Fin t → Option (Fin r), Finsupp.single (witnessIndex a α) (val α)
  have hc : c (witnessIndex a β) = 1 := by
    change (∑ α : Fin t → Option (Fin r), Finsupp.single (witnessIndex a α) (val α) : JCoords (t+1) 0) (witnessIndex a β) = 1
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single β]
    · simp [val, hβ]
    · intro α _ h
      have hn := (witnessIndex_inj a).ne h
      simp [Finsupp.single_apply, hn, Ne.symm hn]
    · simp
  have he : jetRebuild c = frobeniusJetResidual (l := 0) (r := r) (genWord g * variableWord Fin.succ) := by
    rw [residual_word_formula g (by simp [g,ha]) Fin.succ]
    change jetRebuild (∑ α : Fin t → Option (Fin r), Finsupp.single (witnessIndex a α) (val α)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro α _
    change Finsupp.linearCombination (Coeff 0) jetBasisElt (Finsupp.single (witnessIndex a α) (val α)) = _
    rw [Finsupp.linearCombination_single, basis_witness_eq, MvPolynomial.smul_eq_C_mul]
    simp [val, g, cubeScalar, mul_comm]
  intro h
  have hzero : jetRebuild c = jetRebuild (0 : JCoords (t+1) 0) := he.trans (h.trans (map_zero _).symm)
  have hz := jetRebuild_inj hzero
  rw [hz] at hc
  exact zero_ne_one hc

theorem sharp_word_member {k l a : ℕ} (x : Fin k) (z : Poly k l) :
    genWord (List.replicate a x) * z ∈ booleanIdeal k l ^ a := by
  have hb : booleanGenerator (l := l) x ∈ booleanIdeal k l := Ideal.subset_span (Set.mem_range_self x)
  rw [genWord, List.map_replicate, List.prod_replicate]
  exact (booleanIdeal k l ^ a).mul_mem_right _ (Ideal.pow_mem_pow hb a)

theorem sharp_word_degree (a t : ℕ) :
    (genWord (l := 0) (List.replicate a (0 : Fin (t+1))) * variableWord Fin.succ).totalDegree ≤ 2*a+t := by
  have hB : (booleanGenerator (k := t+1) (l := 0) 0).totalDegree ≤ 2 := by
    unfold booleanGenerator
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  have hgen : (genWord (l := 0) (List.replicate a (0 : Fin (t+1)))).totalDegree ≤ 2*a := by
    rw [genWord, List.map_replicate, List.prod_replicate]
    exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left a hB).trans_eq (Nat.mul_comm _ _))
  have hword : (variableWord (l := 0) (Fin.succ : Fin t → Fin (t+1))).totalDegree ≤ t := by
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hgen hword)

end Full

-- Source module: JetCutoff
noncomputable section
namespace Full

theorem complete_jet_cutoff : ExactCutoffStatement := by
  intro a e ha he r
  constructor
  · intro hall
    by_contra! h
    let t := lowZeroCount a r
    let p : Poly (t+1) 0 := genWord (List.replicate a (0 : Fin (t+1))) * variableWord Fin.succ
    have hmem : p ∈ booleanIdeal (t+1) 0 ^ a := sharp_word_member _ _
    have hdeg : p.totalDegree ≤ e := (sharp_word_degree a t).trans (by dsimp [t]; omega)
    exact residual_sharp_word ha (missingChoice a r) (missingScalar_one a r) (hall (t+1) 0 p hmem hdeg)
  · intro h k l p hp hd
    exact jet_cutoff_vanishing ha p hp hd h

end Full

theorem solution : Full.ExactCutoffStatement := Full.complete_jet_cutoff

#print axioms solution
