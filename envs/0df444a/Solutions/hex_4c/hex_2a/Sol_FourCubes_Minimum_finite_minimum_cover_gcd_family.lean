-- Prove2me | solution 1 for FourCubes.Minimum.finite_minimum_cover_gcd_family
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:03:43.325467+00:00
-- url     : https://prove2.me/submissions/8ab90212-6ba4-465e-9bf7-4e1e9f953fdf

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
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Theorems.hex_75.hex_9f.Thm_FourCubes_Eisenstein_isUnit_coefficients
import Theorems.hex_ed.hex_d5.Thm_FourCubes_Minimum_polynomial_pair_gcd_specializes

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}









private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring





end Quadruple



section Formula

variable {R : Type*} [CommRing R]


































private theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring



























end Formula








































end FourCubes

end

section

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein














































private theorem integerRingNorm_eq_norm (x : IntegerRing) : integerRingNorm x = x.norm := by
  change x.re^2 - x.re*x.im + x.im^2 = x.norm
  rw [QuadraticAlgebra.norm_def]
  ring




private theorem integerRing_unit_coefficients {x : IntegerRing} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by
  let f : IntegerRing →* Eisenstein ℤ :=
    { toFun := integerRingCoeffs
      map_one' := rfl
      map_mul' := integerRingCoeffs_mul }
  exact isUnit_coefficients (hx.map f)





















end Eisenstein
end FourCubes

end

section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum


























/-- Comparing both polynomial gcd values against the same evaluated gcd
gives a finite set of ratios once both finite correction sets are known. -/
private theorem finite_gcd_correction_ratios {K : Type*} [Field K] [DecidableEq K]
    (left right : Finset K) {u v common : K}
    (hu : ∃ a ∈ left, common = a*u)
    (hv : ∃ b ∈ right, b ≠ 0 ∧ common = b*v)
    (hleft : ∀ a ∈ left, a ≠ 0) :
    ∃ q ∈ (left ×ˢ right).image (fun p => p.2 / p.1), u = q*v := by
  obtain ⟨a, ha, hA⟩ := hu
  obtain ⟨b, hb, _, hB⟩ := hv
  refine ⟨b/a, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
  apply mul_left_cancel₀ (hleft a ha)
  calc
    a*u = b*v := hA.symm.trans hB
    _ = a*((b/a)*v) := by rw [← mul_assoc, mul_comm a (b/a), div_mul_cancel₀ _ (hleft a ha)]

/-- Choose one correction constant per row. Multiplying each polynomial
gcd by its chosen constant produces a single finite polynomial family
that accounts for every simultaneous rowwise hit. -/
private theorem finite_row_rescaled_polynomial_family {K σ Row : Type*} [Field K] [Fintype Row]
    (gcdRow : Row → MvPolynomial σ K) (ratios : Row → Finset K) :
    ∃ family : Finset (Row → MvPolynomial σ K),
      ∀ (point : σ → K) (target : Row → K),
        (∀ r, ∃ c ∈ ratios r, target r = c * MvPolynomial.eval point (gcdRow r)) →
        ∃ P ∈ family, ∀ r, MvPolynomial.eval point (P r) = target r := by
  classical
  let mapFor (c : ∀ r, ↥(ratios r)) (r : Row) := MvPolynomial.C (c r : K) * gcdRow r
  refine ⟨Finset.univ.image mapFor, fun point target h => ?_⟩
  choose c hc hvalue using h
  let chosen : ∀ r, ↥(ratios r) := fun r => ⟨c r, hc r⟩
  refine ⟨mapFor chosen, Finset.mem_image.mpr ⟨chosen, Finset.mem_univ _, rfl⟩, fun r => ?_⟩
  simpa [mapFor, chosen] using (hvalue r).symm










































private theorem integral_eisenstein_correction_mem {d : Eisenstein.IntegerRing}
    (h : ∃ k : Fin 3, ∃ u : Eisenstein.IntegerRingˣ,
      d = (1-QuadraticAlgebra.omega)^k.val * (u : Eisenstein.IntegerRing)) :
    d ∈ integralEisensteinCorrections := by
  classical
  obtain ⟨k, u, rfl⟩ := h
  unfold integralEisensteinCorrections
  refine Finset.mem_image.mpr ⟨(k, ((u : Eisenstein.IntegerRing).re, (u : Eisenstein.IntegerRing).im)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr
      (Eisenstein.integerRing_unit_coefficients u.isUnit)⟩
  · rfl


















private theorem integralPairGcd_neg_associated (a c : Eisenstein.IntegerRing) :
    Associated (integralPairGcd a c) (integralPairGcd (-a) (-c)) := by
  apply associated_of_dvd_dvd
  · exact EuclideanDomain.dvd_gcd (dvd_neg.mpr (EuclideanDomain.gcd_dvd_left a c))
      (dvd_neg.mpr (EuclideanDomain.gcd_dvd_right a c))
  · exact EuclideanDomain.dvd_gcd (dvd_neg.mp (EuclideanDomain.gcd_dvd_left (-a) (-c)))
      (dvd_neg.mp (EuclideanDomain.gcd_dvd_right (-a) (-c)))

private theorem integral_eisenstein_corrections_mul_unit {d : Eisenstein.IntegerRing}
    (hd : d ∈ integralEisensteinCorrections) (u : Eisenstein.IntegerRingˣ) :
    d * (u : Eisenstein.IntegerRing) ∈ integralEisensteinCorrections := by
  classical
  obtain ⟨⟨k, a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
  have hab := (List.mem_toFinset.mp ((Finset.mem_product.mp hp).2))
  have hN : Eisenstein.integerRingNorm (⟨a, b⟩ : Eisenstein.IntegerRing) = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hUnit : IsUnit (⟨a, b⟩ : Eisenstein.IntegerRing) :=
    Unitary.isUnit_coe (U := ⟨_, QuadraticAlgebra.mem_unitary
      (by rwa [← Eisenstein.integerRingNorm_eq_norm])⟩)
  obtain ⟨v, hv⟩ := hUnit
  rw [← hv, mul_assoc, ← Units.val_mul]
  exact integral_eisenstein_correction_mem ⟨k, v*u, rfl⟩

/-- A simultaneous change of sign in the hit can be absorbed into the
same finite correction list. -/
private theorem integral_pair_correction_neg_target {a c g d : Eisenstein.IntegerRing}
    (hd : d ∈ integralEisensteinCorrections) (h : integralPairGcd a c = d*g) :
    ∃ e ∈ integralEisensteinCorrections, integralPairGcd (-a) (-c) = e*g := by
  obtain ⟨u, hu⟩ := integralPairGcd_neg_associated a c
  refine ⟨d*(u : Eisenstein.IntegerRing), integral_eisenstein_corrections_mul_unit hd u, ?_⟩
  rw [← hu, h]
  ring

end FourCubes.Minimum

end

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

private theorem minimumTestH_cubeSum : minimumTestH.cubeSum = 0 := by
  have h : (minimumTestL p2m_FourCubes_MinimumTestFamily_E)^3 * minimumTestH.cubeSum = 0 := by
    rw [← Quadruple.cubeSum_scale, minimumTestH_mul_L, cubic_cubeSum]
  have hL : minimumTestL p2m_FourCubes_MinimumTestFamily_E ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hL)

private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]







section ShiftedCoordinates

















private theorem testCoeff_injective : Function.Injective testCoeff :=
  IsFractionRing.injective _ _

private theorem testScalar_injective : Function.Injective testScalar :=
  testCoeff_injective.comp (C_injective _ _)

private theorem testE_ne_zero (j : Fin 6) : testE j ≠ 0 :=
  (map_ne_zero_iff testCoeff testCoeff_injective).mpr (X_ne_zero _)











private theorem testLValue_ne_zero : testLValue ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => testE_ne_zero j)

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

private theorem minimumTestToShifted_pair (r : Fin 11) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH
    let c := minimumCubicPair (testScalar QuadraticAlgebra.omega) r
    (minimumTestToShifted p.1, minimumTestToShifted p.2) =
      (C (testLValue^2)*c.1, C (testLValue^2)*c.2) :=
  testChartWith_pair testScalar testE testY testE_ne_zero r

private theorem minimum_test_selected_first_ne_zero (r : Fin 11) :
    (minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)) (minimumGcdRow r) minimumTestH).1 ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst (minimumTestToShifted_pair r)
  dsimp only at h
  rw [hz, map_zero] at h
  exact (mul_ne_zero ((map_ne_zero_iff C (C_injective _ _)).mpr (pow_ne_zero _ testLValue_ne_zero))
    (minimum_cubic_first_ne_zero testScalar testScalar_injective r)) h.symm



end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial







private theorem rowOrder_bijective : ∀ r : Fin 11, Function.Bijective (rowOrder r) := by
  decide







private theorem sum_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  abel

private theorem row_selected_gcd_specializes {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0)
    (s : σ → p2m_FourCubes_MinimumCoverGcd_E) (hs : MinimumTestPrimitive (q.map (eval s))) (r : Fin 11)
    (hrow : let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ d ∈ integralEisensteinCorrections,
      numericalRowGcd r (q.map (eval s)) = d * (minimumSelectedGcd q r).eval s := by
  let x := coordinates q (rowOrder r 0)
  let y := coordinates q (rowOrder r 1)
  let z := coordinates q (rowOrder r 2)
  let w := coordinates q (rowOrder r 3)
  have hsum : x^3+y^3+z^3+w^3 = 0 := by
    have he : (∑ i : Fin 4, (coordinates q (rowOrder r i))^3) =
        ∑ i : Fin 4, (coordinates q i)^3 :=
      Equiv.sum_comp (Equiv.ofBijective _ (rowOrder_bijective r)) (fun i => (coordinates q i)^3)
    exact (sum_four (fun i => (coordinates q (rowOrder r i))^3)).symm.trans
      (he.trans ((sum_four (fun i => (coordinates q i)^3)).trans hq))
  have hprim d (hx : d ∣ x.eval s) (hy : d ∣ y.eval s) (hz : d ∣ z.eval s) (hw : d ∣ w.eval s) :
      d ∣ 1 := by
    have h (i : Fin 4) : d ∣ (coordinates q (rowOrder r i)).eval s := by
      fin_cases i <;> assumption
    have hall (i : Fin 4) : d ∣ (coordinates q i).eval s := by
      obtain ⟨j, rfl⟩ := (rowOrder_bijective r).2 i
      exact h j
    exact hs d (hall 0) (hall 1) (hall 2) (hall 3)
  have he (k : Fin 3) : pairRoot (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E) : MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E) k =
      C (pairRoot (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E) k) := by simp [pairRoot]
  have hrow' : x + C (pairRoot QuadraticAlgebra.omega (minimumGcdRow r).leftRoot)*y ≠ 0 ∨
      z + C (pairRoot QuadraticAlgebra.omega (minimumGcdRow r).rightRoot)*w ≠ 0 := by
    simpa [minimumSelectPair, he, x, y, z, w, coordinates, rowOrder] using hrow
  have h := polynomial_pair_gcd_specializes x y z w hsum
    (minimumGcdRow r).leftRoot (minimumGcdRow r).rightRoot s hprim hrow'
  have hcoord (i : Fin 4) : (coordinates q i).eval s = coordinates (q.map (eval s)) i := by
    fin_cases i <;> rfl
  rw [show x.eval s = coordinates (q.map (eval s)) (rowOrder r 0) from hcoord _,
    show y.eval s = coordinates (q.map (eval s)) (rowOrder r 1) from hcoord _,
    show z.eval s = coordinates (q.map (eval s)) (rowOrder r 2) from hcoord _,
    show w.eval s = coordinates (q.map (eval s)) (rowOrder r 3) from hcoord _] at h
  simpa [x, y, z, w, numericalRowGcd, minimumSelectedGcd, minimumSelectPair,
    coordinates, rowOrder, he] using h

private theorem correction_ne_zero (d : p2m_FourCubes_MinimumCoverGcd_E) (hd : d ∈ integralEisensteinCorrections) : d ≠ 0 := by
  unfold integralEisensteinCorrections at hd
  obtain ⟨⟨k,a,b⟩, hm, rfl⟩ := Finset.mem_image.mp hd
  have hab := List.mem_toFinset.mp (Finset.mem_product.mp hm).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  have hunit : (⟨a,b⟩ : p2m_FourCubes_MinimumCoverGcd_E) ≠ 0 := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  exact mul_ne_zero (pow_ne_zero _ (by decide)) hunit







private theorem correctionsK_ne_zero (a : p2m_FourCubes_MinimumCoverGcd_K) (ha : a ∈ correctionsK) : a ≠ 0 := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  exact (map_ne_zero_iff toK (IsFractionRing.injective _ _)).mpr (correction_ne_zero d hd)

private theorem eval_mapped {σ : Type*} (s : σ → p2m_FourCubes_MinimumCoverGcd_E) (f : MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E) :
    (map toK f).eval (toK ∘ s) = toK (f.eval s) := by
  rw [eval_map]
  simpa only [eval, coe_eval₂Hom, RingHom.comp_id] using (eval₂_comp_left toK (RingHom.id p2m_FourCubes_MinimumCoverGcd_E) s f).symm

/-- For each fixed polynomial four-cube map, a finite family of row
polynomials recovers the eleven evaluated test gcds at every primitive hit.
The row polynomials here use the gcd normalization of the integral ring. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0)
    (hrows : ∀ r : Fin 11, let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ family : Finset (Fin 11 → MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_K),
      ∀ (t : σ → p2m_FourCubes_MinimumCoverGcd_E) (s : TestVariable → p2m_FourCubes_MinimumCoverGcd_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (q.map (eval t) = minimumTestH.map (eval s) ∨
          q.map (eval t) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r, (P r).eval (toK ∘ t) =
          toK ((minimumSelectedGcd minimumTestH r).eval s) := by
  classical
  let ratios := (correctionsK ×ˢ correctionsK).image fun p => p.2/p.1
  obtain ⟨family, hfamily⟩ := finite_row_rescaled_polynomial_family
    (fun r => map toK (minimumSelectedGcd q r)) (fun _ => ratios)
  refine ⟨family, fun t s hs hh => hfamily (toK ∘ t)
    (fun r => toK ((minimumSelectedGcd minimumTestH r).eval s)) (fun r => ?_)⟩
  rw [eval_mapped]
  have hp : MinimumTestPrimitive (q.map (eval t)) := by
    rcases hh with h | h
    · exact h.symm ▸ hs
    · rw [h]
      intro d hx hy hz hw
      exact hs d (by simpa [Quadruple.scale] using hx) (by simpa [Quadruple.scale] using hy)
        (by simpa [Quadruple.scale] using hz) (by simpa [Quadruple.scale] using hw)
  obtain ⟨a, ha, hA⟩ := row_selected_gcd_specializes minimumTestH minimumTestH_cubeSum s hs r
    (Or.inl (minimum_test_selected_first_ne_zero r))
  obtain ⟨b, hb, hB⟩ := row_selected_gcd_specializes q hq t hp r (hrows r)
  let N := numericalRowGcd r (q.map (eval t))
  have hhit : ∃ a' ∈ integralEisensteinCorrections, N = a' * (minimumSelectedGcd minimumTestH r).eval s := by
    rcases hh with h | h
    · exact ⟨a, ha, by simpa only [N, h] using hA⟩
    · unfold N numericalRowGcd
      rw [h, minimumSelectPair_scale]
      simpa only [neg_mul, one_mul, Prod.fst, Prod.snd] using integral_pair_correction_neg_target ha hA
  obtain ⟨a', ha', hA'⟩ := hhit
  exact finite_gcd_correction_ratios correctionsK correctionsK
    (common := toK N)
    ⟨toK a', Finset.mem_image_of_mem _ ha', by rw [hA', map_mul]⟩
    ⟨toK b, Finset.mem_image_of_mem _ hb, correctionsK_ne_zero _ (Finset.mem_image_of_mem _ hb),
      by rw [show N = _ from hB, map_mul]⟩ correctionsK_ne_zero























end FourCubes.Minimum

end
