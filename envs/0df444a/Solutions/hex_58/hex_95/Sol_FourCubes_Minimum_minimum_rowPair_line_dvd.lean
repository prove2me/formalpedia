-- Prove2me | solution 1 for FourCubes.Minimum.minimum_rowPair_line_dvd
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:39.48878+00:00
-- url     : https://prove2.me/submissions/34fc5820-4ae2-4b8d-818f-48c17a441e02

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

set_option autoImplicit false


section

namespace FourCubes.Minimum

























set_option maxHeartbeats 1000000 in
private theorem minimum_rows_vanish_at_base_points :
    ∀ (r : Fin 11) (b : Fin 6), rowValue r (integralMinimumBasePoint b) = (0,0) := by
  decide












/-- Exact binary-cubic expansion using evaluations at the two axes and
at the sum and difference of the two directions. -/
private theorem cubicCoord_binary {R : Type*} [CommRing R] (x y : Triple R) (s t : R)
    (i : Fin 4) :
    2*cubicCoord (addTriple (scaleTriple s x) (scaleTriple t y)) i =
      2*s^3*cubicCoord x i +
      s^2*t*(cubicCoord (addTriple x y) i-cubicCoord (subTriple x y) i-2*cubicCoord y i) +
      s*t^2*(cubicCoord (addTriple x y) i+cubicCoord (subTriple x y) i-2*cubicCoord x i) +
      2*t^3*cubicCoord y i := by
  fin_cases i <;> simp [cubicCoord, addTriple, subTriple, scaleTriple, cubic] <;> ring

private theorem rowPair_binary_zero {R : Type*} [CommRing R]
    (cancelTwo : ∀ a : R, 2*a = 0 → a = 0) (ω : R) (row : MinimumGcdRow) (x y : Triple R)
    (hx : minimumRowPair ω row x = (0,0))
    (hy : minimumRowPair ω row y = (0,0))
    (hAdd : minimumRowPair ω row (addTriple x y) = (0,0))
    (hSub : minimumRowPair ω row (subTriple x y) = (0,0))
    (s t : R) :
    minimumRowPair ω row (addTriple (scaleTriple s x) (scaleTriple t y)) = (0,0) := by
  have zeroComb (i j : Fin 4) (u : R)
      (hX : cubicCoord x i + u*cubicCoord x j = 0)
      (hY : cubicCoord y i + u*cubicCoord y j = 0)
      (hA : cubicCoord (addTriple x y) i + u*cubicCoord (addTriple x y) j = 0)
      (hS : cubicCoord (subTriple x y) i + u*cubicCoord (subTriple x y) j = 0) :
      cubicCoord (addTriple (scaleTriple s x) (scaleTriple t y)) i +
        u*cubicCoord (addTriple (scaleTriple s x) (scaleTriple t y)) j = 0 := by
    apply cancelTwo
    linear_combination cubicCoord_binary x y s t i + u*cubicCoord_binary x y s t j +
      (2*s^3-2*s*t^2)*hX + (2*t^3-2*s^2*t)*hY +
      (s^2*t+s*t^2)*hA + (s*t^2-s^2*t)*hS
  exact Prod.ext
    (zeroComb _ _ _ (congrArg Prod.fst hx) (congrArg Prod.fst hy)
      (congrArg Prod.fst hAdd) (congrArg Prod.fst hSub))
    (zeroComb _ _ _ (congrArg Prod.snd hx) (congrArg Prod.snd hy)
      (congrArg Prod.snd hAdd) (congrArg Prod.snd hSub))

set_option maxHeartbeats 1000000 in
private theorem minimum_rows_line_samples :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) →
      rowValue r (addTriple (integralMinimumBasePoint i) (integralMinimumBasePoint j)) = (0,0) ∧
      rowValue r (subTriple (integralMinimumBasePoint i) (integralMinimumBasePoint j)) = (0,0) := by
  decide



section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes












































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
















end ModularPencil

section FractionPencil

open Polynomial





private theorem lineDet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y v : Triple R) :
    f (lineDet x y v) = lineDet (mapTriple f x) (mapTriple f y) (mapTriple f v) := by
  simp [lineDet, mapTriple]

private theorem line_span {R : Type*} [CommRing R] (x y d v : Triple R)
    (hd : IsUnit (lineDet x y d)) (hv : lineDet x y v = 0) :
    ∃ s t : R, v = addTriple (scaleTriple s x) (scaleTriple t y) := by
  obtain ⟨u, hu⟩ := hd
  let a := lineDet v y d
  let b := lineDet x v d
  refine ⟨↑u⁻¹ * a, ↑u⁻¹ * b, ?_⟩
  suffices he : scaleTriple (lineDet x y d) v =
      addTriple (scaleTriple a x) (scaleTriple b y) by
    have h := congrArg (scaleTriple (↑u⁻¹ : R)) he
    cases v
    simpa [scaleTriple, addTriple, ← hu, mul_add, ← mul_assoc] using h
  have cramer : scaleTriple (lineDet x y d) v =
      addTriple (addTriple (scaleTriple a x) (scaleTriple b y)) (scaleTriple (lineDet x y v) d) := by
    simp only [scaleTriple, addTriple, a, b, lineDet, Triple.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  simpa [hv, addTriple, scaleTriple] using cramer









private theorem minimum_rowPair_zero_on_line {R : Type*} [CommRing R]
    (f : p2m_FourCubes_MinimumGcdTable_E →+* R) (h2 : IsUnit (2 : R)) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) (v : Triple R)
    (hd : IsUnit (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection)))
    (hv : lineDet (mapTriple f (integralMinimumBasePoint i))
      (mapTriple f (integralMinimumBasePoint j)) v = 0) :
    minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) v = (0,0) := by
  rw [lineDet_map] at hd
  obtain ⟨s, t, rfl⟩ := line_span _ _ _ v hd hv
  have transport (w : Triple p2m_FourCubes_MinimumGcdTable_E) (hw : rowValue r w = (0,0)) :
      minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) (mapTriple f w) = (0,0) := by
    unfold mapTriple
    rw [← minimumRowPair_map]
    change (f (rowValue r w).1, f (rowValue r w).2) = (0,0)
    simp [hw]
  obtain ⟨ha, hs⟩ := minimum_rows_line_samples r i j hij
  apply rowPair_binary_zero (fun a ha => (h2.mul_left_cancel (ha.trans (mul_zero _).symm))) _ _ _ _
  · exact transport _ (minimum_rows_vanish_at_base_points r i)
  · exact transport _ (minimum_rows_vanish_at_base_points r j)
  · simpa [mapTriple, addTriple] using transport _ ha
  · simpa [mapTriple, subTriple] using transport _ hs

set_option maxHeartbeats 600000 in
/-- The determinant of a joining line divides both selected cubics after
substitution into any ring where 2 and the transverse determinant are units. -/
theorem _root_.solution {R : Type*} [CommRing R] (f : p2m_FourCubes_MinimumGcdTable_E →+* R)
    (h2 : IsUnit (2 : R)) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) (v : Triple R)
    (hd : IsUnit (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection))) :
    let d := lineDet (mapTriple f (integralMinimumBasePoint i)) (mapTriple f (integralMinimumBasePoint j)) v
    let pair := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) v
    d ∣ pair.1 ∧ d ∣ pair.2 := by
  dsimp only
  let d := lineDet (mapTriple f (integralMinimumBasePoint i)) (mapTriple f (integralMinimumBasePoint j)) v
  let I : Ideal R := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  have hqd : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hqv := (lineDet_map q (mapTriple f (integralMinimumBasePoint i))
    (mapTriple f (integralMinimumBasePoint j)) v).symm.trans hqd
  have hz := minimum_rowPair_zero_on_line (q.comp f) (map_ofNat q 2 ▸ h2.map q)
    r i j hij (mapTriple q v) (hd.map q) hqv
  have he := (minimumRowPair_map q (f QuadraticAlgebra.omega) (minimumGcdRow r) v).trans hz
  exact ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst he)),
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd he))⟩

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
