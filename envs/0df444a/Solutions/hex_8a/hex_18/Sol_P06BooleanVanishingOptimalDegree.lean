-- Prove2me | solution 1 for P06BooleanVanishingOptimalDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T05:35:38.526713+00:00
-- url     : https://prove2.me/submissions/20b1c41b-e4fc-4473-b317-9fe4a21f3147

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Two
import Lean.Elab.Tactic.Omega
import Definitions.hex_13.hex_d3.Def_P06BooleanLift

namespace BooleanLift

open scoped BigOperators

open MvPolynomial

abbrev K := Definitions.Def_P06BooleanLift.K
abbrev Vars (n : ℕ) := Definitions.Def_P06BooleanLift.Vars n
abbrev SourceVars (n : ℕ) := Definitions.Def_P06BooleanLift.SourceVars n
abbrev Poly (α : Type*) := Definitions.Def_P06BooleanLift.Poly α
open Definitions.Def_P06BooleanLift

variable {n : ℕ}

noncomputable section

/-- The Boolean generators `xᵢ² + xᵢ`. -/
def booleanGenerator (i : Vars n) : Poly (Vars n) := X i ^ 2 + X i

def sourceX (i : Vars n) : Poly (SourceVars n) := X (Sum.inl i)
def sourceZ (i : Vars n) : Poly (SourceVars n) := X (Sum.inr i)

def sourceZeroMap : SourceVars n → Poly (Vars n) := Sum.elim (X ·) (fun _ => 0)

def sourceBooleanMap : SourceVars n → Poly (Vars n) :=
  Sum.elim (X ·) booleanGenerator

/-- The one-coordinate lift, with each recurrence step halving the input exponent. -/
def liftPower (i : Vars n) : (e : ℕ) → Poly (SourceVars n)
  | 0 => 1
  | 1 => sourceX i
  | e + 2 =>
      let m := e + 2
      let t := (m + 1) / 2
      sourceX i ^ (m % 2) * (sourceX i + sourceZ i) ^ (m / 2) +
        liftPower i t + sourceX i ^ t
termination_by e => e
decreasing_by omega





private theorem add_self_poly {α : Type*} (p : Poly α) : p + p = 0 := by
  have htwo : (2 : Poly α) = 0 := by
    change (MvPolynomial.C (2 : K) : Poly α) = 0
    have htwoK : (2 : K) = 0 := by decide
    rw [htwoK]
    exact map_zero _
  calc
    p + p = (2 : Poly α) * p := by ring
    _ = 0 := by rw [htwo]; simp

private theorem add_sq_poly {α : Type*} (p q : Poly α) :
    (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  rw [pow_two]
  calc
    (p + q) * (p + q) = (p * p + (p * q + p * q)) + q * q := by ring
    _ = p ^ 2 + q ^ 2 := by simp [pow_two, add_self_poly]

private theorem add_twice_cancel_poly {α : Type*} (p q : Poly α) :
    p + (p + q) = q := by
  rw [← add_assoc, add_self_poly, zero_add]

private theorem sourceShift_strong (i : Vars n) :
    aeval sourceBooleanMap (sourceX i + sourceZ i) = X i ^ 2 := by
  simp only [map_add, sourceX, sourceZ, MvPolynomial.aeval_X,
    sourceBooleanMap, Sum.elim_inl, Sum.elim_inr]
  change X i + (X i ^ 2 + X i) = X i ^ 2
  calc
    X i + (X i ^ 2 + X i) = X i + (X i + X i ^ 2) := by rw [add_comm (X i ^ 2) (X i)]
    _ = X i ^ 2 := add_twice_cancel_poly _ _

private theorem sourceShift_weak (i : Vars n) :
    aeval sourceZeroMap (sourceX i + sourceZ i) = X i := by
  simp [sourceX, sourceZ, sourceZeroMap, MvPolynomial.aeval_X]
private theorem liftPower_strong (i : Vars n) (e : ℕ) :
    aeval sourceBooleanMap (liftPower i e) = X i ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      simp [liftPower]
    | succ e =>
      cases e with
      | zero =>
        simp [liftPower, sourceX, sourceBooleanMap, MvPolynomial.aeval_X]
      | succ e =>
        let m := e + 2
        let t := (m + 1) / 2
        let k := m / 2
        let ε := m % 2
        have ht : t < m := by dsimp [t, m]; omega
        have hrec : aeval sourceBooleanMap (liftPower i t) = X i ^ t := ih t ht
        rw [liftPower]
        simp only [map_add, map_mul, map_pow]
        have hx : aeval sourceBooleanMap (sourceX i) = X i := by
          simp [sourceX, sourceBooleanMap, MvPolynomial.aeval_X]
        have hshift :
            aeval sourceBooleanMap (sourceX i) +
                aeval sourceBooleanMap (sourceZ i) = X i ^ 2 := by
          simpa only [map_add] using sourceShift_strong i
        have hs' :
            X i + aeval sourceBooleanMap (sourceZ i) = X i ^ 2 := by
          simpa only [hx] using hshift
        have hz : aeval sourceBooleanMap (sourceZ i) = X i ^ 2 + X i := by
          calc
            aeval sourceBooleanMap (sourceZ i) =
                X i + (X i + aeval sourceBooleanMap (sourceZ i)) :=
              (add_twice_cancel_poly _ _).symm
            _ = X i + X i ^ 2 := by rw [hs']
            _ = X i ^ 2 + X i := add_comm _ _
        dsimp [t, m] at hrec
        rw [hx, hz, hrec]
        rw [add_comm (X i ^ 2) (X i), add_twice_cancel_poly]
        have hfirst :
            ((X i : Poly (Vars n)) ^ ε) *
                (((X i : Poly (Vars n)) ^ 2) ^ k) =
              (X i : Poly (Vars n)) ^ m := by
          calc
            X i ^ ε * (X i ^ 2) ^ k = X i ^ (ε + 2 * k) := by
              rw [← pow_mul, ← pow_add]
            _ = X i ^ m := by congr 1; dsimp [ε, m, k]; omega
        rw [hfirst]
        calc
          (X i ^ m + X i ^ t) + X i ^ t =
              X i ^ m + (X i ^ t + X i ^ t) := by rw [← add_assoc]
          _ = X i ^ m := by rw [add_self_poly, add_zero]

private theorem liftPower_weak (i : Vars n) (e : ℕ) :
    aeval sourceZeroMap (liftPower i e) = if e = 0 then 1 else X i := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      simp [liftPower]
    | succ e =>
      cases e with
      | zero =>
        simp [liftPower, sourceX, sourceZeroMap, MvPolynomial.aeval_X]
      | succ e =>
        let m := e + 2
        let t := (m + 1) / 2
        let k := m / 2
        let ε := m % 2
        have ht : t < m := by dsimp [t, m]; omega
        have hrec := ih t ht
        have hfirst :
            aeval sourceZeroMap (sourceX i ^ ε * (sourceX i + sourceZ i) ^ k) =
              X i ^ t := by
          rw [map_mul, map_pow, map_pow, sourceShift_weak]
          have hx : aeval sourceZeroMap (sourceX i) = X i := by
            simp [sourceX, sourceZeroMap, MvPolynomial.aeval_X]
          rw [hx, ← pow_add]
          rw [show ε + k = t by dsimp [ε, k, t, m]; omega]
        rw [liftPower]
        simp only [map_add, map_mul, map_pow]
        have hx : aeval sourceZeroMap (sourceX i) = X i := by
          simp [sourceX, sourceZeroMap, MvPolynomial.aeval_X]
        have hz : aeval sourceZeroMap (sourceZ i) = 0 := by
          simp [sourceZ, sourceZeroMap, MvPolynomial.aeval_X]
        have hpower : (X i : Poly (Vars n)) ^ ε * X i ^ k = X i ^ t := by
          rw [← pow_add, show ε + k = t by dsimp [ε, k, t, m]; omega]
        rw [hx, hz, hrec]
        have htpos : 0 < t := by dsimp [t, m]; omega
        simp only [show e + 2 ≠ 0 by omega, if_false, add_zero,
          if_neg (Nat.ne_of_gt htpos)]
        rw [hpower]
        have htEq : (e + 2 + 1) / 2 = t := by dsimp [t, m]
        rw [htEq]
        calc
          (X i ^ t + X i) + X i ^ t =
              (X i ^ t + X i ^ t) + X i := by
                rw [add_assoc, add_comm (X i) (X i ^ t), ← add_assoc]
          _ = X i := by rw [add_self_poly, zero_add]
private theorem sourceX_degree (i : Vars n) :
    (sourceX i).totalDegree = 1 := by
  simp [sourceX]

private theorem sourceZ_degree (i : Vars n) :
    (sourceZ i).totalDegree = 1 := by
  simp [sourceZ]

/-- The recursive one-variable lift has the target ceiling degree. -/
private theorem liftPower_totalDegree (i : Vars n) (e : ℕ) :
    (liftPower i e).totalDegree ≤ (e + 1) / 2 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      simp [liftPower]
    | succ e =>
      cases e with
      | zero =>
        simp [liftPower, sourceX]
      | succ e =>
        let m := e + 2
        let t := (m + 1) / 2
        let k := m / 2
        let ε := m % 2
        have ht : t < m := by dsimp [t, m]; omega
        have hrec := ih t ht
        have hx : (sourceX i).totalDegree = 1 := sourceX_degree i
        have hz : (sourceZ i).totalDegree = 1 := sourceZ_degree i
        have hsum : (sourceX i + sourceZ i).totalDegree ≤ 1 := by
          calc
            (sourceX i + sourceZ i).totalDegree ≤
                max (sourceX i).totalDegree (sourceZ i).totalDegree :=
              totalDegree_add _ _
            _ = 1 := by rw [hx, hz]; rfl
        have hfirst :
            (sourceX i ^ ε * (sourceX i + sourceZ i) ^ k).totalDegree ≤ t := by
          have hpowX : (sourceX i ^ ε).totalDegree ≤ ε := by
            simpa [hx] using totalDegree_pow (sourceX i) ε
          have hpowSum :
              ((sourceX i + sourceZ i) ^ k).totalDegree ≤ k := by
            calc
              ((sourceX i + sourceZ i) ^ k).totalDegree ≤
                  k * (sourceX i + sourceZ i).totalDegree :=
                totalDegree_pow _ _
              _ ≤ k * 1 := Nat.mul_le_mul_left k hsum
              _ = k := by simp
          calc
            (sourceX i ^ ε * (sourceX i + sourceZ i) ^ k).totalDegree ≤
                (sourceX i ^ ε).totalDegree +
                  ((sourceX i + sourceZ i) ^ k).totalDegree :=
              totalDegree_mul _ _
            _ ≤ ε + k := Nat.add_le_add hpowX hpowSum
            _ = t := by dsimp [t, k, ε, m]; omega
        rw [liftPower]
        have htEq : (e + 2 + 1) / 2 = t := by dsimp [t, m]
        rw [htEq]
        calc
          (sourceX i ^ ε * (sourceX i + sourceZ i) ^ k +
              liftPower i t + sourceX i ^ t).totalDegree ≤
              max (max (sourceX i ^ ε * (sourceX i + sourceZ i) ^ k).totalDegree
                (liftPower i t).totalDegree) (sourceX i ^ t).totalDegree := by
            exact (totalDegree_add _ _).trans (max_le_max (totalDegree_add _ _) le_rfl)
          _ ≤ t := by
            have hlast : (sourceX i ^ t).totalDegree ≤ t := by
              simpa [hx] using totalDegree_pow (sourceX i) t
            have hrec' : (liftPower i t).totalDegree ≤ t := by
              have h := hrec
              omega
            simp only [max_le_iff]
            exact ⟨⟨hfirst, hrec'⟩, hlast⟩

/-- Lift a monomial by replacing each coordinate power with its recursive lift. -/
def liftMonomial (e : Vars n →₀ ℕ) (c : K) : Poly (SourceVars n) :=
  C c * ∏ i : Vars n, liftPower i (e i)

/-- The lifted monomial evaluates back to its source monomial at Z=B. -/
theorem liftMonomial_boolean (e : Vars n →₀ ℕ) (c : K) :
    aeval sourceBooleanMap (liftMonomial e c) = monomial e c := by
  calc
    aeval sourceBooleanMap (liftMonomial e c) =
        C c * ∏ i : Vars n, X i ^ e i := by
      simp [liftMonomial, liftPower_strong]
    _ = monomial e c := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      simp

def liftPolynomial (p : Poly (Vars n)) : Poly (SourceVars n) :=
  ∑ e ∈ p.support, liftMonomial e (coeff e p)

def weakFactor (e : Vars n →₀ ℕ) (i : Vars n) : Poly (Vars n) :=
  if e i = 0 then 1 else X i

def weakMonomial (e : Vars n →₀ ℕ) (c : K) : Poly (Vars n) :=
  C c * ∏ i : Vars n, weakFactor e i

def weakPolynomial (p : Poly (Vars n)) : Poly (Vars n) :=
  ∑ e ∈ p.support, weakMonomial e (coeff e p)

/-- Setting Z=0 in the recursive lift gives its multilinear representative. -/
theorem liftPolynomial_zero (p : Poly (Vars n)) :
    aeval sourceZeroMap (liftPolynomial p) = weakPolynomial p := by
  classical
  unfold liftPolynomial weakPolynomial liftMonomial weakMonomial weakFactor
  simp [liftPower_weak]

private theorem weakFactor_degreeOf (e : Vars n →₀ ℕ) (i j : Vars n) :
    (weakFactor e j).degreeOf i ≤ if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases he : e i = 0 <;> simp [weakFactor, he]
  · by_cases he : e j = 0 <;> simp [weakFactor, he, hij, degreeOf_X_of_ne]

private theorem weakMonomial_degreeOf (e : Vars n →₀ ℕ) (c : K) (i : Vars n) :
    (weakMonomial e c).degreeOf i ≤ 1 := by
  unfold weakMonomial
  calc
    (C c * ∏ j : Vars n, weakFactor e j).degreeOf i ≤
        (C c).degreeOf i + (∏ j : Vars n, weakFactor e j).degreeOf i :=
      degreeOf_mul_le _ _ _
    _ ≤ ∑ j : Vars n, (weakFactor e j).degreeOf i := by
      simp only [degreeOf_C, zero_add]
      exact degreeOf_prod_le i Finset.univ (fun j : Vars n => weakFactor e j)
    _ ≤ ∑ j : Vars n, (if i = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      exact weakFactor_degreeOf e i j
    _ = 1 := by simp

private theorem weakPolynomial_degreeOf (p : Poly (Vars n)) (i : Vars n) :
    (weakPolynomial p).degreeOf i ≤ 1 := by
  classical
  unfold weakPolynomial
  calc
    (∑ e ∈ p.support, weakMonomial e (coeff e p)).degreeOf i ≤
        p.support.sup (fun e => (weakMonomial e (coeff e p)).degreeOf i) :=
      degreeOf_sum_le i p.support (fun e => weakMonomial e (coeff e p))
    _ ≤ 1 := by
      apply Finset.sup_le
      intro e he
      exact weakMonomial_degreeOf e (coeff e p) i

private theorem eval_weakFactor (e : Vars n →₀ ℕ) (a : Vars n → K)
    (i : Vars n) :
    eval a (weakFactor e i) = if e i = 0 then 1 else a i := by
  unfold weakFactor
  split_ifs <;> simp

private theorem zmodTwo_pow (a : K) (e : ℕ) :
    a ^ e = if e = 0 then 1 else a := by
  have hval : a.val = 0 ∨ a.val = 1 := by
    have hlt := ZMod.val_lt a
    omega
  rw [← ZMod.natCast_zmod_val a]
  rcases hval with h | h
  · rw [h]
    cases e <;> simp
  · rw [h]
    cases e <;> simp

theorem weakPolynomial_eval (p : Poly (Vars n)) (a : Vars n → K) :
    aeval a (weakPolynomial p) = aeval a p := by
  classical
  calc
    aeval a (weakPolynomial p) =
        ∑ e ∈ p.support, aeval a (weakMonomial e (coeff e p)) := by
      unfold weakPolynomial
      rw [map_sum]
    _ = ∑ e ∈ p.support, aeval a (monomial e (coeff e p)) := by
      apply Finset.sum_congr rfl
      intro e he
      calc
        aeval a (weakMonomial e (coeff e p)) =
            coeff e p * ∏ i : Vars n, (if e i = 0 then 1 else a i) := by
          simp [weakMonomial, MvPolynomial.aeval_C, eval_weakFactor]
        _ = aeval a (monomial e (coeff e p)) := by
          rw [MvPolynomial.aeval_monomial]
          simp [Finsupp.prod_fintype, zmodTwo_pow]
    _ = aeval a p := by
      rw [← map_sum, ← p.as_sum]



/-- The lifted polynomial evaluates to P at Z=B. -/
theorem liftPolynomial_boolean (p : Poly (Vars n)) :
    aeval sourceBooleanMap (liftPolynomial p) = p := by
  classical
  unfold liftPolynomial
  rw [map_sum]
  simp only [liftMonomial_boolean]
  exact p.as_sum.symm


/-- Coordinatewise exponent growth `aᵢ + 2bᵢ` costs at most the source
monomial degree `∑ᵢ(aᵢ+bᵢ)`. This is the arithmetic core of the
certificate-degree lower bound. -/
theorem supportCost_le_sourceMonomialDegree
    (e : Vars n →₀ ℕ) (a b : Vars n → ℕ)
    (he : ∀ i, e i ≤ a i + b i + b i) :
    supportCost e ≤
      (∑ i : Vars n, a i) + (∑ i : Vars n, b i) := by
  unfold supportCost
  calc
    (∑ i : Vars n, (e i + 1) / 2) ≤
        ∑ i : Vars n, (a i + b i) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := he i
      have hceil : (e i + 1) / 2 ≤ (a i + 1) / 2 + b i := by omega
      omega
    _ = (∑ i : Vars n, a i) + (∑ i : Vars n, b i) := by
      simp [Finset.sum_add_distrib]

private theorem booleanGenerator_degreeOf (i j : Vars n) :
    (booleanGenerator j).degreeOf i ≤ if i = j then 2 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [booleanGenerator]
    exact (degreeOf_add_le i _ _).trans
      (max_le (by simpa using degreeOf_pow_le i (X i) 2) (by simp))
  · simp only [if_neg hij, booleanGenerator]
    exact (degreeOf_add_le i _ _).trans
      (max_le (by simpa using degreeOf_X_pow_of_ne 2 hij)
        (by simpa using degreeOf_X_of_ne hij))

private theorem booleanGenerator_degreeOf_eq (i j : Vars n) :
    (booleanGenerator j).degreeOf i = if i = j then 2 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [booleanGenerator]
    have hlt : (X i : Poly (Vars n)).degreeOf i <
        (X i ^ 2 : Poly (Vars n)).degreeOf i := by simp
    rw [degreeOf_add_eq_of_degreeOf_lt hlt]
    simp
  · rw [booleanGenerator]
    have hpow : (X j ^ 2 : Poly (Vars n)).degreeOf i = 0 := by
      simpa using degreeOf_X_pow_of_ne 2 hij
    have hlin : (X j : Poly (Vars n)).degreeOf i = 0 := by
      simpa using degreeOf_X_of_ne hij
    have hadd := degreeOf_add_le i (X j ^ 2 : Poly (Vars n)) (X j)
    rw [hpow, hlin] at hadd
    simpa [hij] using le_antisymm hadd (Nat.zero_le _)

private theorem sourceBooleanMap_degreeOf (i : Vars n) (v : SourceVars n) :
    (sourceBooleanMap v).degreeOf i =
      if v = Sum.inl i then 1 else if v = Sum.inr i then 2 else 0 := by
  cases v with
  | inl j =>
    by_cases hji : j = i
    · subst j
      simp [sourceBooleanMap]
    · have hij : i ≠ j := Ne.symm hji
      simp only [sourceBooleanMap, Sum.elim_inl, Sum.inl.injEq,
        Sum.inl_ne_inr]
      rw [degreeOf_X]
      simp [hij, hji]
  | inr j =>
    by_cases hji : j = i
    · subst j
      simp [sourceBooleanMap, booleanGenerator_degreeOf_eq]
    · have hij : i ≠ j := fun h => hji h.symm
      simp [sourceBooleanMap, booleanGenerator_degreeOf_eq, hij, hji]



private theorem degreeOf_aeval_monomial_bound {α β : Type*}
    (a : α → Poly β) (e : α →₀ ℕ) (c : K) (i : β) :
    (aeval a (monomial e c)).degreeOf i ≤
      ∑ j ∈ e.support, e j * (a j).degreeOf i := by
  rw [MvPolynomial.aeval_monomial]
  calc
    (C c * ∏ j ∈ e.support, a j ^ e j).degreeOf i ≤
        (C c).degreeOf i + (∏ j ∈ e.support, a j ^ e j).degreeOf i :=
      degreeOf_mul_le _ _ _
    _ ≤ 0 + ∑ j ∈ e.support, (a j ^ e j).degreeOf i := by
      simp only [degreeOf_C, zero_add]
      exact degreeOf_prod_le i e.support (fun j => a j ^ e j)
    _ ≤ ∑ j ∈ e.support, e j * (a j).degreeOf i := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro j hj
      simpa using degreeOf_pow_le i (a j) (e j)

private theorem sourceExponentSum (e : SourceVars n →₀ ℕ) :
    (∑ i : Vars n, e (Sum.inl i)) + (∑ i : Vars n, e (Sum.inr i)) =
      e.sum (fun _ x => x) := by
  rw [e.sum_fintype (fun _ x => x) (fun _ => rfl)]
  simp [Fintype.sum_sum_type]

private theorem source_monomial_degreeOf_bound
    (e : SourceVars n →₀ ℕ) (c : K) (i : Vars n) :
    (aeval sourceBooleanMap (monomial e c)).degreeOf i ≤ e (Sum.inl i) + 2 * e (Sum.inr i) := by
  calc
    (aeval sourceBooleanMap (monomial e c)).degreeOf i ≤
        ∑ v ∈ e.support, e v * (sourceBooleanMap v).degreeOf i :=
      degreeOf_aeval_monomial_bound sourceBooleanMap e c i
    _ ≤
        ∑ v ∈ e.support,
          (if v = Sum.inl i then e v else if v = Sum.inr i then 2 * e v else 0) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [sourceBooleanMap_degreeOf]
      split_ifs <;> simp [Nat.mul_comm] <;> omega
    _ ≤ ∑ v : SourceVars n,
          (if v = Sum.inl i then e v else if v = Sum.inr i then 2 * e v else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro v hv hnot
      positivity
    _ = e (Sum.inl i) + 2 * e (Sum.inr i) := by
      simp

private theorem sourceExponentSum_le_totalDegree
    (e : SourceVars n →₀ ℕ) (S : Poly (SourceVars n))
    (he : e ∈ S.support) :
    (∑ i : Vars n, e (Sum.inl i)) + (∑ i : Vars n, e (Sum.inr i)) ≤
      S.totalDegree := by
  rw [sourceExponentSum]
  simpa using MvPolynomial.le_totalDegree he

/-- Every certificate has at least the asserted support cost. -/
theorem certificate_degree_lower
    (p : Poly (Vars n)) (S : Poly (SourceVars n))
    (hc : IsCertificate p S) :
    BooleanDegree p ≤ S.totalDegree := by
  classical
  have hrepr :
      p = ∑ e ∈ S.support, aeval sourceBooleanMap (monomial e (coeff e S)) := by
    calc
      p = aeval sourceBooleanMap S := hc.2.symm
      _ = ∑ e ∈ S.support, aeval sourceBooleanMap (monomial e (coeff e S)) := by
        conv_lhs => rw [S.as_sum]
        rw [map_sum]
  have hsupport :
      p.support ⊆ S.support.biUnion
        (fun e => (aeval sourceBooleanMap (monomial e (coeff e S))).support) := by
    rw [hrepr]
    exact support_sum
  have hcost : ∀ e ∈ p.support, supportCost e ≤ S.totalDegree := by
    intro e he
    obtain ⟨f, hf, heq⟩ := Finset.mem_biUnion.mp (hsupport he)
    have hcoord : ∀ i : Vars n, e i ≤ f (Sum.inl i) + f (Sum.inr i) + f (Sum.inr i) := by
      intro i
      have hedeg := le_degreeOf_of_mem_support i heq
      have hsubst := source_monomial_degreeOf_bound f (coeff f S) i
      omega
    have hweight := supportCost_le_sourceMonomialDegree e
      (fun i => f (Sum.inl i)) (fun i => f (Sum.inr i)) hcoord
    exact hweight.trans (sourceExponentSum_le_totalDegree f S hf)
  unfold BooleanDegree
  apply Finset.sup_le
  intro e he
  exact hcost e he

private theorem liftMonomial_totalDegree (e : Vars n →₀ ℕ) (c : K) :
    (liftMonomial e c).totalDegree ≤ supportCost e := by
  unfold liftMonomial supportCost
  calc
    (C c * ∏ i : Vars n, liftPower i (e i)).totalDegree ≤
        (C c).totalDegree + (∏ i : Vars n, liftPower i (e i)).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Vars n, (liftPower i (e i)).totalDegree := by
      simp only [totalDegree_C, zero_add]
      exact totalDegree_finsetProd Finset.univ (fun i : Vars n => liftPower i (e i))
    _ ≤ ∑ i : Vars n, (e i + 1) / 2 := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro i hi
      exact liftPower_totalDegree i (e i)

private theorem liftPolynomial_totalDegree (p : Poly (Vars n)) :
    (liftPolynomial p).totalDegree ≤ BooleanDegree p := by
  classical
  unfold liftPolynomial
  apply totalDegree_finsetSum_le
  intro e he
  exact (liftMonomial_totalDegree e (coeff e p)).trans <| by
    unfold BooleanDegree
    exact Finset.le_sup he

private theorem weakPolynomial_eq_zero_of_vanishes
    (p : Poly (Vars n)) (hp : VanishesOnBooleanPoints p) :
    weakPolynomial p = 0 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
    (weakPolynomial p) (fun _ : Vars n => Finset.univ)
  · intro i
    have hdeg := weakPolynomial_degreeOf p i
    simpa using hdeg
  · intro a ha
    have hvan : eval a (weakPolynomial p) = 0 := by
      rw [← MvPolynomial.aeval_eq_eval]
      rw [weakPolynomial_eval]
      exact hp a
    exact hvan

/-- The canonical lift is an optimal certificate for every Boolean-vanishing polynomial. -/
theorem P0604_proof :
    Definitions.Def_P06BooleanLift.MainStatement (n := n) := by
  intro p hp0 hpvan
  have hzero := weakPolynomial_eq_zero_of_vanishes p hpvan
  let S := liftPolynomial p
  have hcert : IsCertificate p S := by
    constructor
    · dsimp [S]
      change aeval sourceZeroMap (liftPolynomial p) = 0
      rw [liftPolynomial_zero, hzero]
    · dsimp [S]
      exact liftPolynomial_boolean p
  refine ⟨⟨S, hcert, ?_⟩, ?_⟩
  · exact le_antisymm
      (liftPolynomial_totalDegree p)
      (certificate_degree_lower p S hcert)
  · intro T hT
    exact certificate_degree_lower p T hT

/-- A verified n=1 certificate example; it is auxiliary, not the general theorem. -/
def examplePolynomial : Poly (Vars 1) :=
  X (0 : Fin 1) ^ 4 + X 0

def exampleCertificate : Poly (SourceVars 1) :=
  sourceZ (0 : Fin 1) ^ 2 + sourceZ 0

theorem exampleCertificate_valid :
    IsCertificate examplePolynomial exampleCertificate := by
  constructor
  · simp [exampleCertificate, sourceZeroMap, sourceZ]
  · have hcancel :
        (X (0 : Fin 1) ^ 2 : Poly (Vars 1)) +
          (X 0 ^ 2 + X 0) = X 0 :=
      add_twice_cancel_poly _ _
    simp only [examplePolynomial, exampleCertificate, map_add, map_pow,
      MvPolynomial.aeval_X, sourceBooleanMap, Sum.elim_inr, sourceZ,
      booleanGenerator, add_sq_poly]
    rw [show (X (0 : Fin 1) ^ 2 : Poly (Vars 1)) ^ 2 =
      X (0 : Fin 1) ^ 4 by rw [pow_two, ← pow_add]]
    rw [add_assoc, hcancel]



end

end BooleanLift

open Definitions.Def_P06BooleanLift

/-- Platform root theorem, with the complete exported contract. -/
theorem solution {n : ℕ} (p : Poly (Vars n)) :
    p ≠ 0 →
      (∀ a : Vars n → K, MvPolynomial.aeval a p = 0) →
      (∃ S : Poly (SourceVars n), IsCertificate p S ∧
        S.totalDegree = BooleanDegree p) ∧
      ∀ S : Poly (SourceVars n), IsCertificate p S →
        BooleanDegree p ≤ S.totalDegree := by
  intro hp hvanish
  exact BooleanLift.P0604_proof (n := n) p hp hvanish

#print axioms BooleanLift.certificate_degree_lower
#print axioms BooleanLift.P0604_proof
#print axioms solution
