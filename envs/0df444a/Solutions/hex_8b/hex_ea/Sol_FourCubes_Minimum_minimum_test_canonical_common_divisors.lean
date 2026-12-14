-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_canonical_common_divisors
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:05:14.579945+00:00
-- url     : https://prove2.me/submissions/c0e4dc83-6d7c-4020-b5f8-437f18dfb6b8

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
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
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Theorems.hex_a2.hex_80.Thm_FourCubes_Minimum_minimum_cubic_common_divisors
import Theorems.hex_26.hex_70.Thm_FourCubes_Minimum_minimum_test_exceptional_exact_over
import Theorems.hex_9e.hex_af.Thm_FourCubes_Minimum_minimum_test_line_dvd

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

/-- Both selected cubics retain degree three on the integral pencil. -/
private theorem minimum_integral_pencil_degrees (r : Fin 11) :
    (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.natDegree = 3 ∧
    (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2.natDegree = 3 := by
  have lead : ∀ r : Fin 11, pencilA r 3 ≠ 0 ∧ pencilB r 3 ≠ 0 := by decide
  have full (p : Polynomial p2m_FourCubes_MinimumGcdTable_E) (a : Fin 4 → ZMod 43) (ha : p.map pencilReduce = pencilPoly a)
      (hp : p.natDegree ≤ 3) (hla : a 3 ≠ 0) : p.natDegree = 3 := by
    apply hp.antisymm
    have h : (p.map pencilReduce).natDegree = 3 := ha ▸
      natDegree_eq_of_le_of_coeff_ne_zero (pencilPoly_degree_le _) (pencilPoly_coeff3 _ ▸ hla)
    exact h ▸ natDegree_map_le
  exact ⟨full _ _ (congrArg Prod.fst (integralPencil_mod43 r)) (minimumPencilPair_degree_le _ _).1
    (lead r).1, full _ _ (congrArg Prod.snd (integralPencil_mod43 r)) (minimumPencilPair_degree_le _ _).2
    (lead r).2⟩



end ModularPencil

section FractionPencil

open Polynomial





private theorem lineDet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y v : Triple R) :
    f (lineDet x y v) = lineDet (mapTriple f x) (mapTriple f y) (mapTriple f v) := by
  simp [lineDet, mapTriple]









private theorem minimum_line_endpoints_distinct :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) → i ≠ j := by
  decide





variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]





set_option maxHeartbeats 600000 in
private theorem minimumPencilPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : Fin 11) :
    ((minimumPencilPair ω r).1.map f, (minimumPencilPair ω r).2.map f) =
      minimumPencilPair (f ω) r := by
  have h := minimumRowPair_map (Polynomial.mapRingHom f)
    (C ω) (minimumGcdRow r) ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  simpa only [minimumPencilPair, coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
    map_sub, map_neg, map_ofNat, map_X] using h







end FractionPencil

section CubicRows

open Polynomial











private theorem minimumCubicPair_on_pencil {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    let q := MvPolynomial.eval₂Hom C cubicPencilCoordinate
    (q (minimumCubicPair ω r).1, q (minimumCubicPair ω r).2) = minimumPencilPair ω r := by
  have h := minimumRowPair_map (MvPolynomial.eval₂Hom C cubicPencilCoordinate)
    (MvPolynomial.C ω) (minimumGcdRow r)
    (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩ : Triple (MvPolynomial (Fin 3) K))
  simpa [minimumCubicPair, minimumPencilPair, cubicPencilCoordinate] using h



private theorem minimum_pencil_first_degree {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    (minimumPencilPair (f QuadraticAlgebra.omega) r).1.natDegree = 3 := by
  have h : (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map f =
      (minimumPencilPair (f QuadraticAlgebra.omega) r).1 :=
    congrArg Prod.fst (minimumPencilPair_map f QuadraticAlgebra.omega r)
  rw [← h, natDegree_map_eq_of_injective hf]
  exact (minimum_integral_pencil_degrees r).1

private theorem minimum_cubic_first_ne_zero {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    (minimumCubicPair (f QuadraticAlgebra.omega) r).1 ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst (minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r)
  dsimp only at h
  rw [hz, map_zero] at h
  simpa [← h] using minimum_pencil_first_degree f hf r







end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



























private theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm



private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]







section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)

private theorem testChartWith_L :
    testChartWith g e y (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = C (∏ j, e j) := by
  simp only [minimumTestL, map_prod, testChartWith, eval₂Hom_X']

private theorem testChartWith_VCoord (he : ∀ j, e j ≠ 0) (k : Fin 3) :
    testChartWith g e y (minimumTestVCoord k) = C (∏ j, e j) * X k := by
  simp only [minimumTestVCoord, map_add, map_mul, map_sum, map_prod]
  rw [testChartWith_L]
  simp only [testChartWith, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply]
  rw [← map_prod C]
  rw [mul_sub, sub_add, sub_eq_self]
  rw [testChartShift, map_sum, Finset.mul_sum]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_prod C, ← map_mul C, ← map_mul C, ← map_mul C]
  congr 1
  rw [show (∏ l, e l) = (∏ l ∈ Finset.univ.erase j, e l) * e j from
    (Finset.prod_erase_mul Finset.univ e hj).symm]
  field_simp [he]

private theorem test_scale_cancel {R : Type*} [CommRing R] [IsDomain R] {s : R}
    (hs : s ≠ 0) {A B : Quadruple R} (h : A.scale s = B.scale s) : A = B := by
  apply Quadruple.ext
  · exact mul_left_cancel₀ hs (congrArg Quadruple.x h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.y h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.z h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.w h)

private theorem test_scale_scale {R : Type*} [CommRing R] (Q : Quadruple R) (s t : R) :
    (Q.scale t).scale s = Q.scale (s*t) := by
  cases Q
  simp only [Quadruple.scale, mul_assoc]

private theorem testChartWith_H (he : ∀ j, e j ≠ 0) :
    minimumTestH.map (testChartWith g e y) =
      (cubic ⟨X 0, X 1, X 2⟩).scale (C ((∏ j, e j)^2)) := by
  let L := ∏ j, e j
  let q := testChartWith g e y
  have h := congrArg (Quadruple.map q) minimumTestH_mul_L
  rw [test_scale_map, testChartWith_L, test_cubic_map] at h
  change (minimumTestH.map q).scale (C L) =
      cubic ⟨q (minimumTestVCoord 0), q (minimumTestVCoord 1), q (minimumTestVCoord 2)⟩ at h
  simp only [q, testChartWith_VCoord g e y he] at h
  rw [test_cubic_scale (C L) ⟨X 0, X 1, X 2⟩] at h
  have hne : (C L : MvPolynomial (Fin 3) F) ≠ 0 :=
    (map_ne_zero_iff C (C_injective _ _)).mpr (Finset.prod_ne_zero_iff.mpr fun j _ => he j)
  have hL : (C L : MvPolynomial (Fin 3) F)^3 = C L * C (L^2) := by
    rw [map_pow]
    ring
  rw [hL, ← test_scale_scale] at h
  exact test_scale_cancel hne h

private theorem minimumSelectPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : MinimumGcdRow) (Q : Quadruple R) :
    (f (minimumSelectPair ω r Q).1, f (minimumSelectPair ω r Q).2) =
      minimumSelectPair (f ω) r (Q.map f) := by
  have h (i : Fin 4) : f (![Q.x, Q.y, Q.z, Q.w] i) =
      ![(Q.map f).x, (Q.map f).y, (Q.map f).z, (Q.map f).w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, map_add, map_mul, h, pairRoot, map_pow]

private theorem minimumSelectPair_scale {R : Type*} [CommRing R] (ω s : R) (r : MinimumGcdRow)
    (Q : Quadruple R) :
    minimumSelectPair ω r (Q.scale s) =
      (s*(minimumSelectPair ω r Q).1, s*(minimumSelectPair ω r Q).2) := by
  have h (i : Fin 4) : ![(Q.scale s).x, (Q.scale s).y, (Q.scale s).z, (Q.scale s).w] i =
      s * ![Q.x, Q.y, Q.z, Q.w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, h]
  apply Prod.ext <;> dsimp only <;> ring

private theorem testChartWith_pair (he : ∀ j, e j ≠ 0) (r : Fin 11) :
    let ω : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E := C QuadraticAlgebra.omega
    let p := minimumSelectPair ω (minimumGcdRow r) minimumTestH
    let c := minimumCubicPair (g QuadraticAlgebra.omega) r
    let q := testChartWith g e y
    (q p.1, q p.2) = (C ((∏ j, e j)^2) * c.1, C ((∏ j, e j)^2) * c.2) := by
  dsimp only
  have h := minimumSelectPair_map (testChartWith g e y)
    (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
  have hω : testChartWith g e y (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) =
      C (g QuadraticAlgebra.omega) := eval₂Hom_C _ _ _
  rw [hω, testChartWith_H g e y he, minimumSelectPair_scale] at h
  exact h







end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)

















private theorem minimumTestVCoord_map (k : Fin 3) :
    map f (minimumTestVCoord k) = minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
  simp only [minimumTestVCoord, minimumShiftedNumerator, map_add, map_mul,
    minimumTestL, map_X, map_sum, map_prod, map_C, baseCoordinateIntegral_eq]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  ring



private theorem lineDet_over_eq (i j : Fin 6) (v : Triple (MvPolynomial TestVariable K)) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) v =
      ∑ k : Fin 3, C (minimumLineCoefficients (f QuadraticAlgebra.omega) i j k) *
        ![v.a,v.b,v.c] k := by
  have h (l : Fin 6) : mapTriple (C.comp f) (integralMinimumBasePoint l) =
      mapTriple (C : K →+* MvPolynomial TestVariable K)
        (minimumBasePointValue (f QuadraticAlgebra.omega) l) :=
    congrArg (mapTriple (C : K →+* MvPolynomial TestVariable K)) (basePointIntegral_eq f l)
  rw [h i, h j]
  simp [lineDet, mapTriple, Fin.sum_univ_succ, minimumLineCoefficients]
  ring

private theorem lineDet_testV_eq (i j : Fin 6) (hij : i ≠ j) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) (mapTriple (map f) minimumTestV) =
      X (.inl i) * X (.inl j) * minimumLinePolynomial (f QuadraticAlgebra.omega) i j := by
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let c : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  have hc : Function.Injective c := IsFractionRing.injective A F
  have he (k : Fin 3) : ![(mapTriple (map f) minimumTestV).a,
      (mapTriple (map f) minimumTestV).b, (mapTriple (map f) minimumTestV).c] k =
      minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
    fin_cases k <;> exact minimumTestVCoord_map f _
  have hC (x : K) : c (C x) = algebraMap K F x := c.commutes x
  have hL : ∏ l : Fin 6, c (X (.inl l)) =
      c (X (.inl i)) * c (X (.inl j)) *
        ∏ l ∈ (Finset.univ.erase i).erase j, c (X (.inl l)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  apply hc
  rw [lineDet_over_eq]
  simp only [he, map_sum, map_mul, hC, minimumShiftedNumerator_image _ c hc,
    minimum_line_polynomial_image _ c hc, hL]
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring





private theorem minimumTestRow_map (r : Fin 11) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
    (map f p.1, map f p.2) = minimumTestRow f r := by
  have h := minimumSelectPair_map (map f : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* MvPolynomial TestVariable K)
    (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
  simpa only [map_C, minimumTestRow, minimumTestHOver] using h















private theorem fieldChart_map {F : Type*} [Field F] (j : TestParameterRing K →+* F)
    (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
    fieldChart f j (map f p) =
      testChartWith ((j.comp C).comp f) (fun n => j (X (.inl n))) (fun n => j (X (.inr n))) p := by
  unfold fieldChart
  rw [eval₂Hom_map_hom]
  rfl

private theorem fieldChart_row {F : Type*} [Field F] (j : TestParameterRing K →+* F)
    (he : ∀ n : Fin 6, j (X (.inl n)) ≠ 0) (r : Fin 11) :
    let c := minimumCubicPair (((j.comp C).comp f) QuadraticAlgebra.omega) r
    let L := ∏ n : Fin 6, j (X (.inl n))
    (fieldChart f j (minimumTestRow f r).1, fieldChart f j (minimumTestRow f r).2) =
      (C (L^2)*c.1, C (L^2)*c.2) := by
  rw [← minimumTestRow_map f r]
  dsimp only
  rw [fieldChart_map, fieldChart_map]
  exact testChartWith_pair _ _ _ he r



private theorem fieldChart_constant {F : Type*} [Field F] (j : TestParameterRing K →+* F)
    (hj : Function.Injective j) (p : MvPolynomial TestVariable K) (a : F)
    (h : fieldChart f j p = C a) :
    testSplit K p = C ((testSplit K p).constantCoeff) := by
  let s := testChartShift ((j.comp C).comp f) (fun n => j (X (.inl n))) (fun n => j (X (.inr n)))
  let shift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F := eval₂Hom C (fun k => X k-C (s k))
  let unshift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F := eval₂Hom C (fun k => X k+C (s k))
  have hinv : unshift.comp shift = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, shift, unshift, eval₂Hom_C]
    · intro k
      simp only [RingHom.comp_apply, RingHom.id_apply, shift, unshift, eval₂Hom_X', map_sub, eval₂Hom_C,
        add_sub_cancel_right]
  have hshift : shift (map j (testSplit K p)) = C a := by
    rw [fieldChart_split f j] at h
    exact h
  have hm : map j (testSplit K p) = C a := by
    have h1 := DFunLike.congr_fun hinv (map j (testSplit K p))
    rw [RingHom.comp_apply, hshift] at h1
    simpa only [RingHom.id_apply, unshift, eval₂Hom_C] using h1.symm
  have ha : j ((testSplit K p).constantCoeff) = a := by
    simpa only [constantCoeff_map, constantCoeff_C] using congrArg constantCoeff hm
  apply map_injective j hj
  rw [hm, map_C, ha]

private theorem fieldChart_line {F : Type*} [Field F] (emb : TestParameterRing K →+* F)
    (he : ∀ n : Fin 6, emb (X (.inl n)) ≠ 0) (r : Fin 11) (i j : Fin 6)
    (hline : (minimumGcdRow r).linePair = some (i,j)) :
    fieldChart f emb (minimumLinePolynomial (f QuadraticAlgebra.omega) i j) =
      C (∏ n ∈ (Finset.univ.erase i).erase j, emb (X (.inl n))) *
        minimumCubicFactor ((emb.comp C).comp f) r := by
  let q := fieldChart f emb
  let e (n : Fin 6) := emb (X (.inl n))
  let y (n : Fin 6) := emb (X (.inr n))
  let g := (emb.comp C).comp f
  let L := ∏ n, e n
  have hij := minimum_line_endpoints_distinct r i j hline
  have hL : L = e i * e j * ∏ n ∈ (Finset.univ.erase i).erase j, e n := by
    unfold L
    rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) e (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have hq (n : Fin 6) : q (X (.inl n)) = C (e n) := by
    simp only [q, fieldChart, eval₂Hom_X', e]
  have hbase (b : Triple p2m_FourCubes_MinimumTestFamily_E) : mapTriple q (mapTriple (C.comp f) b) = mapTriple (C.comp g) b := by
    simp only [mapTriple, q, fieldChart, RingHom.comp_apply, eval₂Hom_C, g]
  have hV (k : Fin 3) : q (map f (minimumTestVCoord k)) = C L * X k := by
    rw [fieldChart_map]
    exact testChartWith_VCoord g e y he k
  have h := congrArg q (lineDet_testV_eq f i j hij)
  rw [lineDet_map, hbase, hbase, map_mul, map_mul, hq, hq] at h
  have hv : mapTriple q (mapTriple (map f) minimumTestV) = ⟨C L*X 0, C L*X 1, C L*X 2⟩ := by
    rw [show mapTriple q (mapTriple (map f) minimumTestV) =
      ⟨q (map f (minimumTestVCoord 0)), q (map f (minimumTestVCoord 1)),
        q (map f (minimumTestVCoord 2))⟩ from rfl, hV, hV, hV]
  rw [hv] at h
  have hdet : lineDet (mapTriple (C.comp g) (integralMinimumBasePoint i))
      (mapTriple (C.comp g) (integralMinimumBasePoint j))
      (⟨C L*X 0, C L*X 1, C L*X 2⟩ : Triple (MvPolynomial (Fin 3) F)) =
      C L * minimumCubicFactor g r := by
    rw [minimumCubicFactor, hline]
    simp only [lineDet]
    ring
  rw [hdet, hL, map_mul, map_mul, mul_assoc (C (e i) * C (e j))] at h
  have hne : (C (e i)*C (e j) : MvPolynomial (Fin 3) F) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (he i)) (C_ne_zero.mpr (he j))
  exact (mul_left_cancel₀ hne h).symm

private theorem unsplit_C_e (i : Fin 6) :
    (testSplit K).symm (C (X (.inl i))) = X (.inl i) := by
  apply (testSplit K).injective
  rw [RingEquiv.apply_symm_apply]
  change C (X (.inl i)) = sumRingEquiv K _ _ (rename testSplitVariables (X (.inl i)))
  simp [testSplitVariables, sumRingEquiv_X_inr]

/-- A prime of the e,y coefficient ring which divides a test row must
divide one of the six e variables. Reduce at the prime and apply the
shifted chart over the fraction field of that quotient. -/
private theorem base_prime_divides_e (hf : Function.Injective f) (r : Fin 11)
    (p : TestParameterRing K) (hp : Prime p)
    (h : (testSplit K).symm (C p) ∣ (minimumTestRow f r).1) :
    ∃ i : Fin 6, X (.inl i) ∣ p := by
  classical
  by_contra hn
  let I : Ideal (TestParameterRing K) := Ideal.span {p}
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let F := FractionRing ((TestParameterRing K) ⧸ I)
  let emb : TestParameterRing K →+* F := (algebraMap _ F).comp (Ideal.Quotient.mk I)
  have hzero (a : TestParameterRing K) : emb a = 0 ↔ p ∣ a := by
    change (algebraMap ((TestParameterRing K) ⧸ I) F) ((Ideal.Quotient.mk I) a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have he (i : Fin 6) : emb (X (.inl i)) ≠ 0 := by
    intro hz
    have hpX : p ∣ (X (.inl i) : TestParameterRing K) := (hzero _).mp hz
    have hX : Prime (X (.inl i) : TestParameterRing K) := X_prime
    have ha : Associated (X (.inl i)) p :=
      (hX.irreducible.dvd_iff.mp hpX).resolve_left hp.not_unit
    exact hn ⟨i, ha.dvd⟩
  have hkill : fieldChart f emb ((testSplit K).symm (C p)) = 0 := by
    rw [fieldChart_split f emb]
    simp only [RingHom.comp_apply]
    rw [show (testSplit K).toRingHom ((testSplit K).symm (C p)) = C p from
      (testSplit K).apply_symm_apply _, map_C, (hzero _).mpr (dvd_refl p), map_zero, map_zero]
  have hz := map_dvd (fieldChart f emb) h
  rw [hkill, zero_dvd_iff] at hz
  have hrow := congrArg Prod.fst (fieldChart_row f emb he r)
  dsimp only at hrow
  rw [hz] at hrow
  have hunit : C ((∏ n : Fin 6, emb (X (.inl n)))^2) ≠ (0 : MvPolynomial (Fin 3) F) :=
    C_ne_zero.mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun n _ => he n))
  have hg : Function.Injective ((emb.comp C).comp f) := (emb.comp C).injective.comp hf
  exact (mul_ne_zero hunit (minimum_cubic_first_ne_zero _ hg r)) hrow.symm



private theorem canonicalGcd_dvd (hf : Function.Injective f) (r : Fin 11) :
    minimumTestCanonicalGcd f r ∣ (minimumTestRow f r).1 ∧
    minimumTestCanonicalGcd f r ∣ (minimumTestRow f r).2 := by
  cases hline : (minimumGcdRow r).linePair with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simpa only [minimumTestCanonicalGcd, hline] using minimum_test_line_dvd f hf r i j hline
  | none =>
    cases hd : (minimumGcdRow r).doublePoint with
    | none => simp [minimumTestCanonicalGcd, hline, hd]
    | some i =>
      simpa only [minimumTestCanonicalGcd, hline, hd] using
        (minimum_test_exceptional_exact_over f hf r i).1.mpr hd

private theorem fieldChart_canonical_associated {F : Type*} [Field F]
    (emb : TestParameterRing K →+* F) (he : ∀ n : Fin 6, emb (X (.inl n)) ≠ 0) (r : Fin 11) :
    Associated (fieldChart f emb (minimumTestCanonicalGcd f r)) (minimumCubicFactor ((emb.comp C).comp f) r) := by
  cases hline : (minimumGcdRow r).linePair with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [minimumTestCanonicalGcd, hline, fieldChart_line f emb he r i j hline]
    have hu : IsUnit (C (∏ n ∈ (Finset.univ.erase i).erase j, emb (X (.inl n))) :
        MvPolynomial (Fin 3) F) :=
      (Finset.prod_ne_zero_iff.mpr fun n _ => he n).isUnit.map C
    exact associated_of_dvd_dvd (hu.mul_left_dvd.mpr (dvd_refl _)) (dvd_mul_left _ _)
  | none =>
    rw [minimumCubicFactor, hline, minimumTestCanonicalGcd, hline, associated_one_iff_isUnit]
    cases hd : (minimumGcdRow r).doublePoint with
    | none => simpa only [map_one] using (isUnit_one : IsUnit (1 : MvPolynomial (Fin 3) F))
    | some i =>
      have h : fieldChart f emb (X (.inl i)) = C (emb (X (.inl i))) := by
        simp only [fieldChart, eval₂Hom_X']
      rw [h]
      exact (he i).isUnit.map C

private theorem canonicalGcd_at_double (r : Fin 11) (i : Fin 6)
    (hi : (minimumGcdRow r).doublePoint = some i) :
    minimumTestCanonicalGcd f r = X (.inl i) := by
  have h : ∀ (r : Fin 11) (i : Fin 6), (minimumGcdRow r).doublePoint = some i →
      (minimumGcdRow r).linePair = none := by decide
  simp only [minimumTestCanonicalGcd, h r i hi, hi]

/-- In the original fifteen-variable polynomial ring the common divisors
are exactly the divisors of the corresponding table entry. -/
theorem _root_.solution (hf : Function.Injective f) (r : Fin 11)
    (p : MvPolynomial TestVariable K) :
    (p ∣ (minimumTestRow f r).1 ∧ p ∣ (minimumTestRow f r).2) ↔
      p ∣ minimumTestCanonicalGcd f r := by
  classical
  let B := MvPolynomial TestVariable K
  let A := TestParameterRing K
  let F := FractionRing A
  let emb : A →+* F := algebraMap A F
  let a := fieldChart f emb
  let g : p2m_FourCubes_MinimumTestFamily_E →+* F := (emb.comp C).comp f
  letI : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid B
  let q := minimumTestRow f r
  let d := minimumTestCanonicalGcd f r
  let G := gcd q.1 q.2
  obtain ⟨hd₁,hd₂⟩ := canonicalGcd_dvd f hf r
  constructor
  · rintro ⟨hp₁,hp₂⟩
    apply (dvd_gcd hp₁ hp₂).trans
    change G ∣ d
    obtain ⟨u,hu⟩ := dvd_gcd hd₁ hd₂
    change G = d*u at hu
    have he (i : Fin 6) : emb (X (.inl i)) ≠ 0 :=
      (map_ne_zero_iff emb (IsFractionRing.injective A F)).mpr (X_ne_zero _)
    have hg : Function.Injective g := (emb.comp C).injective.comp hf
    let b := minimumCubicPair (g QuadraticAlgebra.omega) r
    let D := minimumCubicFactor g r
    have hchart := fieldChart_row f emb he r
    have h1 : a q.1 = C ((∏ i : Fin 6, emb (X (.inl i)))^2)*b.1 := congrArg Prod.fst hchart
    have h2 : a q.2 = C ((∏ i : Fin 6, emb (X (.inl i)))^2)*b.2 := congrArg Prod.snd hchart
    have hL : IsUnit (C ((∏ i : Fin 6, emb (X (.inl i)))^2) : MvPolynomial (Fin 3) F) :=
      (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => he i)).isUnit.map C
    have hga := map_dvd a (gcd_dvd_left q.1 q.2)
    have hgb := map_dvd a (gcd_dvd_right q.1 q.2)
    rw [h1, hL.dvd_mul_left] at hga
    rw [h2, hL.dvd_mul_left] at hgb
    have hD : a G ∣ D := (minimum_cubic_common_divisors g hg r _).mp ⟨hga,hgb⟩
    have hassoc : Associated (a d) D := fieldChart_canonical_associated f emb he r
    have hGa := hD.trans hassoc.symm.dvd
    have hne : a d ≠ 0 := by
      intro hz
      have hdvd := ((minimum_cubic_common_divisors g hg r D).mpr dvd_rfl).1
      exact minimum_cubic_first_ne_zero g hg r (zero_dvd_iff.mp (hz ▸ hassoc.dvd.trans hdvd))
    have huunit : IsUnit (a u) := by
      rw [hu, map_mul] at hGa
      have hh : a d * a u ∣ a d * 1 := by simpa only [mul_one] using hGa
      exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hne).mp hh)
    obtain ⟨c,_,hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp huunit
    let s := (testSplit K u).constantCoeff
    have huC : testSplit K u = C s := fieldChart_constant f emb (IsFractionRing.injective A F) u c hcu
    have hus : u = (testSplit K).symm (C s) :=
      (RingEquiv.symm_apply_apply (testSplit K) u).symm.trans (congrArg (testSplit K).symm huC)
    have hsu : IsUnit s := by
      by_contra hn
      have hs0 : s ≠ 0 := by
        intro hz
        exact not_isUnit_zero ((show a u = 0 by rw [hus, hz, map_zero, map_zero, map_zero]) ▸ huunit)
      obtain ⟨v,hv,hdv⟩ := WfDvdMonoid.exists_irreducible_factor hn hs0
      have huv : (testSplit K).symm (C v) ∣ u := by
        rw [hus]
        exact map_dvd (testSplit K).symm.toRingHom (map_dvd C hdv)
      have hfirst : (testSplit K).symm (C v) ∣ q.1 :=
        huv.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_left q.1 q.2))
      obtain ⟨i,hi⟩ := base_prime_divides_e f hf r v hv.prime hfirst
      have hex : X (.inl i) ∣ u := by
        rw [← unsplit_C_e]
        exact (map_dvd (testSplit K).symm.toRingHom (map_dvd C hi)).trans huv
      have he₁ : X (.inl i) ∣ q.1 := hex.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_left q.1 q.2))
      have he₂ : X (.inl i) ∣ q.2 := hex.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_right q.1 q.2))
      obtain ⟨hDouble,hNot⟩ := minimum_test_exceptional_exact_over f hf r i
      have hdi : d = X (.inl i) := canonicalGcd_at_double f r i (hDouble.mp ⟨he₁,he₂⟩)
      have hsq : (X (.inl i))^2 ∣ G := by
        rw [hu, hdi, pow_two]
        exact mul_dvd_mul_left _ hex
      exact hNot ⟨hsq.trans (gcd_dvd_left _ _), hsq.trans (gcd_dvd_right _ _)⟩
    have huB : IsUnit u := hus ▸ (hsu.map C).map (testSplit K).symm.toRingHom
    exact (huB.dvd_mul_right.mp (hu ▸ dvd_refl G))
  · exact fun h => ⟨h.trans hd₁, h.trans hd₂⟩











end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
