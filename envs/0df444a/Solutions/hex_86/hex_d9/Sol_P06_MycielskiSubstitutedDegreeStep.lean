-- Prove2me | solution 1 for P06_MycielskiSubstitutedDegreeStep
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:15:30.557432+00:00
-- url     : https://prove2.me/submissions/4913e84b-bfff-4130-b1b4-66892beccdc6

import Definitions.hex_63.hex_0b.Def_P06_MycielskiSubstitutedDegreeStepModel
import Theorems.hex_bd.hex_95.Thm_P06_MycielskiSymbolicDegreeStep
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
noncomputable section
namespace Mycielski.SubstitutionDegree
open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep

/-- Polynomial substitution multiplies total degree by at most the maximum
image degree. This is an ordinary-polynomial statement, not an evaluation-only
or Boolean-equivalence bound. -/
theorem totalDegree_aeval_le {σ : Type} (f : σ → P) (k : Nat)
    (hf : ∀ i, (f i).totalDegree ≤ k) (p : MvPolynomial σ (ZMod 2)) :
    (MvPolynomial.aeval f p).totalDegree ≤ k * p.totalDegree := by
  classical
  have hsum : MvPolynomial.aeval f p =
      ∑ m ∈ p.support, MvPolynomial.aeval f
        (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum]
  rw [hsum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.aeval_monomial]
  have hprod : (m.prod fun i e => f i ^ e).totalDegree ≤
      k * m.sum (fun _ e => e) := by
    change (∏ i ∈ m.support, f i ^ m i).totalDegree ≤
      k * (∑ i ∈ m.support, m i)
    calc
      _ ≤ ∑ i ∈ m.support, (f i ^ m i).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, k * m i := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ m i * (f i).totalDegree := MvPolynomial.totalDegree_pow (f i) (m i)
          _ ≤ m i * k := Nat.mul_le_mul_left (m i) (hf i)
          _ = k * m i := Nat.mul_comm _ _
      _ = k * (∑ i ∈ m.support, m i) := by rw [Finset.mul_sum]
  have hconstant : (algebraMap (ZMod 2) P (MvPolynomial.coeff m p)).totalDegree = 0 := by
    change (MvPolynomial.C (MvPolynomial.coeff m p) : P).totalDegree = 0
    simp
  have hmul := MvPolynomial.totalDegree_mul
    (algebraMap (ZMod 2) P (MvPolynomial.coeff m p)) (m.prod fun i e => f i ^ e)
  have hmon := MvPolynomial.le_totalDegree hm
  have hbound := Nat.mul_le_mul_left k hmon
  omega

/-- The concrete Mycielski recoloring maps three degree-one inputs to degree at
most three. -/
theorem recolor_totalDegree_le_three (x s y : P)
    (hx : x.totalDegree ≤ 1) (hs : s.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) :
    (recolor x s y).totalDegree ≤ 3 := by
  have hone := MvPolynomial.totalDegree_add (1 : P) x
  have hsy := MvPolynomial.totalDegree_mul s y
  have hterm := MvPolynomial.totalDegree_mul (s * y) (1 + x)
  have hsum := MvPolynomial.totalDegree_add x (s * y * (1 + x))
  simp only [MvPolynomial.totalDegree_one] at hone
  unfold recolor
  omega


end Mycielski.SubstitutionDegree

open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep Mycielski.SymbolicSubstitution

theorem solution {σ V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (oldQ : Nat → Slot V E q → MvPolynomial σ (ZMod 2))
    (recoloring : Nat → σ → P) (d : Nat)
    (hOld : ∀ a, a ≤ q → ∀ i, (oldQ a i).totalDegree ≤ d - 1)
    (hRecolor : ∀ a, a ≤ q → ∀ i, (recoloring a i).totalDegree ≤ 3)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q,
        substitutedCoefficients oldQ recoloring a i * oldClause q x y left right a i) = 1) :
    (∀ x0 s0 y0 : P, x0.totalDegree ≤ 1 → s0.totalDegree ≤ 1 → y0.totalDegree ≤ 1 →
      (recolor x0 s0 y0).totalDegree ≤ 3) ∧
    symbolicCertificate q w x y left right (zeroSources q) 0
      (substitutedCoefficients oldQ recoloring) = 0 ∧
    symbolicCertificate q w x y left right (nativeSources q w x y left right)
      (apexCoverage (q + 1) w) (substitutedCoefficients oldQ recoloring) = 1 ∧
    (symbolicCertificate q w x y left right src apexSource
      (substitutedCoefficients oldQ recoloring)).totalDegree ≤
        3 * (d - 1) + 3 * q + 2  := by
  have hQ : ∀ a, a ≤ q → ∀ i,
      (substitutedCoefficients oldQ recoloring a i).totalDegree ≤ 3 * (d - 1) := by
    intro a ha i
    have h := Mycielski.SubstitutionDegree.totalDegree_aeval_le
      (recoloring a) 3 (hRecolor a ha) (oldQ a i)
    have h' := Nat.mul_le_mul_left 3 (hOld a ha i)
    dsimp [substitutedCoefficients]
    omega
  refine ⟨Mycielski.SubstitutionDegree.recolor_totalDegree_le_three, ?_⟩
  exact P06_MycielskiSymbolicDegreeStep hq w x y left right src hw hx hy hsrc
    apexSource hApex (substitutedCoefficients oldQ recoloring) d hQ oldCertificate

#print axioms solution
