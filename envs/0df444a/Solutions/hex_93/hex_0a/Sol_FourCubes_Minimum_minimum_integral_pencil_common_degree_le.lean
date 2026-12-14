-- Prove2me | solution 1 for FourCubes.Minimum.minimum_integral_pencil_common_degree_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:37:05.490074+00:00
-- url     : https://prove2.me/submissions/9cf00449-97f6-4785-a9f0-11fe56bc94c9

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Theorems.hex_a5.hex_ac.Thm_FourCubes_Minimum_factor_degrees_of_full_specialization

set_option autoImplicit false


section

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes



















private theorem pencilPoly_eval (a : Fin 4 → ZMod 43) (t : ZMod 43) :
    (pencilPoly a).eval t = pencilValue a t := by simp [pencilPoly, pencilValue, mul_comm t (a 3)]

private theorem pencilPoly_degree_le (a : Fin 4 → ZMod 43) : (pencilPoly a).natDegree ≤ 3 := by
  have step (c : ZMod 43) (p : Polynomial (ZMod 43)) {n : ℕ} (h : p.natDegree ≤ n) :
      (C c + X*p).natDegree ≤ 1+n :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (by simp) h)
  exact step _ _ (step _ _ (step _ _ (n := 0) (by simp)))

private theorem pencil_eq_of_eval (a b : Polynomial (ZMod 43))
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6)
    (h : ∀ t : ZMod 43, a.eval t = b.eval t) : a = b := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id h
  rw [ZMod.card]
  exact (max_le ha hb).trans_lt (by decide)

set_option maxHeartbeats 2500000 in
private theorem pencil_values_match :
    ∀ (r : Fin 11) (t : ZMod 43),
      minimumRowPair 6 (minimumGcdRow r) ⟨2+7*t,-3+11*t,5-13*t⟩ =
        (pencilValue (pencilA r) t, pencilValue (pencilB r) t) := by
  decide

set_option maxHeartbeats 2500000 in
private theorem pencil_certificate_values :
    ∀ (r : Fin 11) (t : ZMod 43),
      pencilValue (pencilU r) t * pencilValue (pencilA r) t +
          pencilValue (pencilV r) t * pencilValue (pencilB r) t = pencilValue (pencilD r) t ∧
      pencilValue (pencilA r) t = pencilValue (pencilD r) t * pencilValue (pencilQA r) t ∧
      pencilValue (pencilB r) t = pencilValue (pencilD r) t * pencilValue (pencilQB r) t := by
  decide

private theorem pencil_certificate (r : Fin 11) :
    pencilPoly (pencilU r) * pencilPoly (pencilA r) +
        pencilPoly (pencilV r) * pencilPoly (pencilB r) = pencilPoly (pencilD r) ∧
    pencilPoly (pencilA r) = pencilPoly (pencilD r) * pencilPoly (pencilQA r) ∧
    pencilPoly (pencilB r) = pencilPoly (pencilD r) * pencilPoly (pencilQB r) := by
  have single (a) : (pencilPoly a).natDegree ≤ 6 := (pencilPoly_degree_le a).trans (by decide)
  have product (a b) : (pencilPoly a * pencilPoly b).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (pencilPoly_degree_le a) (pencilPoly_degree_le b)
  refine ⟨pencil_eq_of_eval _ _
    (natDegree_add_le_of_degree_le (product _ _) (product _ _)) (single _) ?_,
    pencil_eq_of_eval _ _ (single _) (product _ _) ?_,
    pencil_eq_of_eval _ _ (single _) (product _ _) ?_⟩
  · intro t
    simpa only [eval_add, eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).1
  · intro t
    simpa only [eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).2.1
  · intro t
    simpa only [eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).2.2

private theorem pencilD_shape (r : Fin 11) : pencilD r =
    (if (minimumGcdRow r).linePair.isSome then ![pencilD r 0,1,0,0] else ![1,0,0,0]) := by
  have h : ∀ r : Fin 11, pencilD r =
      (if (minimumGcdRow r).linePair.isSome then ![pencilD r 0,1,0,0] else ![1,0,0,0]) := by decide
  exact h r

/-- The common divisor certified by the modular Bézout identities has
degree zero in exceptional rows and one in line rows. -/
private theorem pencilD_degree (r : Fin 11) :
    (pencilPoly (pencilD r)).natDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  by_cases h : (minimumGcdRow r).linePair.isSome
  · nth_rw 1 [pencilD_shape r]
    simp only [if_pos h]
    simp [pencilPoly, add_comm]
  · nth_rw 1 [pencilD_shape r]
    simp [pencilPoly, h]






private theorem pencil_cubic_coordinate_degree {R : Type*} [CommRing R] [IsDomain R] (i : Fin 4) :
    (cubicCoord (⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩ : Triple (Polynomial R)) i).natDegree ≤ 3 := by
  let a : Polynomial R := C 2+C 7*X
  let b : Polynomial R := C (-3)+C 11*X
  let c : Polynomial R := C 5-C 13*X
  let p := a^2+a*b+b^2
  let q := p-3*c*(a+b-c)
  have hlin (u v : R) : (C u + C v * (X : Polynomial R)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (p := C v) (q := X) (m := 0) (n := 1) (by simp) (by simp))
  have ha := hlin (2 : R) 7
  have hb := hlin (-3 : R) 11
  have hc : c.natDegree ≤ 1 := by
    change (C (5 : R) - C (13 : R) * X).natDegree ≤ 1
    exact natDegree_sub_le_of_le (p := C (5 : R)) (m := 1) (by simp)
      (natDegree_mul_le_of_le (p := C (13 : R)) (q := X) (m := 0) (n := 1) (by simp) (by simp))
  have hp : p.natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 ha) (natDegree_mul_le_of_le ha hb))
      (natDegree_pow_le_of_le 2 hb)
  have h3 : (3 : Polynomial R).natDegree ≤ 0 := by rw [← map_ofNat C]; simp
  have hq : q.natDegree ≤ 2 :=
    natDegree_sub_le_of_le hp (natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 hc)
      (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le ha hb) hc))
  have han : (-(q*b)).natDegree ≤ 3 := by
    rw [natDegree_neg]
    exact natDegree_mul_le_of_le hq hb
  have hcn : (-(q*c)).natDegree ≤ 3 := by
    rw [natDegree_neg]
    exact natDegree_mul_le_of_le hq hc
  fin_cases i
  · change (q*a+p*c).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hq ha) (natDegree_mul_le_of_le hp hc)
  · change (q*c+p*(c-a)).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hq hc)
      (natDegree_mul_le_of_le hp (natDegree_sub_le_of_le hc ha))
  · change (-(q*b)-p*c).natDegree ≤ 3
    exact natDegree_sub_le_of_le han (natDegree_mul_le_of_le hp hc)
  · change (-(q*c)+p*(b-c)).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le hcn (natDegree_mul_le_of_le hp (natDegree_sub_le_of_le hb hc))

private theorem minimumPencilPair_degree_le {R : Type*} [CommRing R] [IsDomain R] (ω : R) (r : Fin 11) :
    (minimumPencilPair ω r).1.natDegree ≤ 3 ∧ (minimumPencilPair ω r).2.natDegree ≤ 3 := by
  let v : Triple (Polynomial R) := ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  let row := minimumGcdRow r
  have h (i j : Fin 4) (k : Fin 3) :
      (cubicCoord v i + C (pairRoot ω k)*cubicCoord v j).natDegree ≤ 3 := by
    exact natDegree_add_le_of_degree_le (pencil_cubic_coordinate_degree i)
      (natDegree_mul_le_of_le (m := 0) (by simp) (pencil_cubic_coordinate_degree j))
  have hc (k : Fin 3) : pairRoot (C ω) k = C (pairRoot ω k) := by simp [pairRoot]
  change (cubicCoord v row.leftFirst + pairRoot (C ω) row.leftRoot*cubicCoord v row.leftSecond).natDegree ≤ 3 ∧
    (cubicCoord v row.rightFirst + pairRoot (C ω) row.rightRoot*cubicCoord v row.rightSecond).natDegree ≤ 3
  rw [hc, hc]
  exact ⟨h _ _ _, h _ _ _⟩

private theorem minimumRowPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (row : MinimumGcdRow) (v : Triple R) :
    (f (minimumRowPair ω row v).1, f (minimumRowPair ω row v).2) =
      minimumRowPair (f ω) row ⟨f v.a, f v.b, f v.c⟩ := by
  have hc (i : Fin 4) : f (cubicCoord v i) = cubicCoord ⟨f v.a, f v.b, f v.c⟩ i := by
    fin_cases i <;> simp [cubicCoord, cubic, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  apply Prod.ext
  · change f (cubicCoord v row.leftFirst + pairRoot ω row.leftRoot*cubicCoord v row.leftSecond) =
      cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.leftFirst +
        pairRoot (f ω) row.leftRoot*cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.leftSecond
    simp [pairRoot, hc]
  · change f (cubicCoord v row.rightFirst + pairRoot ω row.rightRoot*cubicCoord v row.rightSecond) =
      cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.rightFirst +
        pairRoot (f ω) row.rightRoot*cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.rightSecond
    simp [pairRoot, hc]

private theorem minimumPencilPair_mod43 (r : Fin 11) :
    minimumPencilPair (6 : ZMod 43) r = (pencilPoly (pencilA r), pencilPoly (pencilB r)) := by
  have he (t : ZMod 43) :
      ((minimumPencilPair (6 : ZMod 43) r).1.eval t, (minimumPencilPair (6 : ZMod 43) r).2.eval t) =
        (pencilValue (pencilA r) t, pencilValue (pencilB r) t) := by
    unfold minimumPencilPair
    change (evalRingHom t _, evalRingHom t _) = _
    rw [minimumRowPair_map]
    simpa only [coe_evalRingHom, eval_C, eval_X, map_add, map_sub, map_mul] using pencil_values_match r t
  apply Prod.ext
  · apply pencil_eq_of_eval _ _ ((minimumPencilPair_degree_le _ _).1.trans (by decide))
      ((pencilPoly_degree_le _).trans (by decide))
    intro t
    simpa only [pencilPoly_eval] using congrArg Prod.fst (he t)
  · apply pencil_eq_of_eval _ _ ((minimumPencilPair_degree_le _ _).2.trans (by decide))
      ((pencilPoly_degree_le _).trans (by decide))
    intro t
    simpa only [pencilPoly_eval] using congrArg Prod.snd (he t)




private theorem pencilReduce_omega : pencilReduce (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) = 6 := by decide

private theorem integralPencil_mod43 (r : Fin 11) :
    ((minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map pencilReduce,
      (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2.map pencilReduce) =
      (pencilPoly (pencilA r), pencilPoly (pencilB r)) := by
  have h := minimumRowPair_map (Polynomial.mapRingHom pencilReduce)
    (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E)) (minimumGcdRow r)
    ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  have h' : ((minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map pencilReduce,
      (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2.map pencilReduce) =
      minimumPencilPair (6 : ZMod 43) r := by
    simpa only [minimumPencilPair, coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
      map_sub, map_neg, map_ofNat, map_X, pencilReduce_omega] using h
  exact h'.trans (minimumPencilPair_mod43 r)

private theorem pencilPoly_coeff3 (a : Fin 4 → ZMod 43) : (pencilPoly a).coeff 3 = a 3 := by
  have h : pencilPoly a = C (a 0) + C (a 1)*X + C (a 2)*X^2 + C (a 3)*X^3 := by
    unfold pencilPoly
    ring
  rw [h]
  simp [coeff_add]



/-- The integral pencil has no common factor of degree larger than the
degree in the manuscript. Reduction keeps the full cubic degree, so it
also keeps the degree of every factor of the first polynomial. -/
theorem _root_.solution (r : Fin 11)
    (g : Polynomial p2m_FourCubes_MinimumGcdTable_E)
    (ha : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1)
    (hb : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  have hmod := integralPencil_mod43 r
  have hA : ((minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map pencilReduce) =
      pencilPoly (pencilA r) := congrArg Prod.fst hmod
  have hB : ((minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2.map pencilReduce) =
      pencilPoly (pencilB r) := congrArg Prod.snd hmod
  have lead : ∀ r : Fin 11, pencilA r 3 ≠ 0 := by decide
  have degA : (pencilPoly (pencilA r)).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (pencilPoly_degree_le _) (pencilPoly_coeff3 _ ▸ lead r)
  have hne : (pencilPoly (pencilA r)) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at degA
    contradiction
  have hfull : ((minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map pencilReduce).natDegree =
      (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.natDegree := by
    apply le_antisymm natDegree_map_le
    rw [hA, degA]
    exact (minimumPencilPair_degree_le _ _).1
  have hgdegree : (g.map pencilReduce).natDegree = g.natDegree := by
    obtain ⟨b, hb'⟩ := ha
    rw [hb'] at hfull hA
    exact (factor_degrees_of_full_specialization pencilReduce g b (hA ▸ hne) hfull).1
  have ha' := map_dvd (Polynomial.mapRingHom pencilReduce) ha
  have hb' := map_dvd (Polynomial.mapRingHom pencilReduce) hb
  change g.map pencilReduce ∣ _ at ha' hb'
  rw [coe_mapRingHom, hA] at ha'
  rw [coe_mapRingHom, hB] at hb'
  have hD : g.map pencilReduce ∣ pencilPoly (pencilD r) := by
    rw [← (pencil_certificate r).1]
    exact dvd_add (dvd_mul_of_dvd_right ha' _) (dvd_mul_of_dvd_right hb' _)
  have hDne : pencilPoly (pencilD r) ≠ 0 := by
    intro hz
    exact hne ((pencil_certificate r).2.1.trans (by rw [hz, zero_mul]))
  rw [← pencilD_degree r, ← hgdegree]
  exact natDegree_le_of_dvd hD hDne

end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

end
