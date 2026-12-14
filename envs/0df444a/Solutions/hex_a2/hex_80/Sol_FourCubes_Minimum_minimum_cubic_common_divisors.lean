-- Prove2me | solution 1 for FourCubes.Minimum.minimum_cubic_common_divisors
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:03:51.034903+00:00
-- url     : https://prove2.me/submissions/15f93342-19a7-418c-ae20-846c3a4d3cd9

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
import Theorems.hex_0e.hex_58.Thm_FourCubes_Minimum_minimum_fraction_pencil_gcd_degree
import Theorems.hex_58.hex_95.Thm_FourCubes_Minimum_minimum_rowPair_line_dvd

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













set_option maxHeartbeats 1000000 in
private theorem minimum_lines_transverse :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) →
      lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection ≠ 0 := by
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





/-- The pencil's common-divisor bound survives any extension of its
coefficient field, by mapping the univariate Bézout identity. -/
private theorem minimum_pencil_common_degree_le {S : Type*} [Field S]
    (f : p2m_FourCubes_MinimumGcdTable_E →+* S) (hf : Function.Injective f) (r : Fin 11) (g : Polynomial S)
    (ha : g ∣ (minimumPencilPair (f QuadraticAlgebra.omega) r).1)
    (hb : g ∣ (minimumPencilPair (f QuadraticAlgebra.omega) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  classical
  let j := algebraMap p2m_FourCubes_MinimumGcdTable_E (FractionRing p2m_FourCubes_MinimumGcdTable_E)
  let k : FractionRing p2m_FourCubes_MinimumGcdTable_E →+* S := IsFractionRing.lift hf
  let p := minimumPencilPair (j QuadraticAlgebra.omega) r
  let D := EuclideanDomain.gcd p.1 p.2
  have hk : k (j QuadraticAlgebra.omega) = f QuadraticAlgebra.omega :=
    IsFractionRing.lift_algebraMap hf _
  have hm := minimumPencilPair_map k (j QuadraticAlgebra.omega) r
  rw [hk] at hm
  have hA : p.1.map k = (minimumPencilPair (f QuadraticAlgebra.omega) r).1 := congrArg Prod.fst hm
  have hB : p.2.map k = (minimumPencilPair (f QuadraticAlgebra.omega) r).2 := congrArg Prod.snd hm
  have hgD : g ∣ D.map k := by
    dsimp only [D]
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hA, hB]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have hD : D ≠ 0 := by
    intro hz
    have ha0 := (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have he : (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map j = p.1 :=
      congrArg Prod.fst (minimumPencilPair_map j QuadraticAlgebra.omega r)
    rw [← he, Polynomial.map_eq_zero_iff (IsFractionRing.injective p2m_FourCubes_MinimumGcdTable_E (FractionRing p2m_FourCubes_MinimumGcdTable_E))] at ha0
    simpa [ha0] using (minimum_integral_pencil_degrees r).1
  calc
    g.natDegree ≤ (D.map k).natDegree :=
      natDegree_le_of_dvd hgD ((Polynomial.map_ne_zero_iff k.injective).mpr hD)
    _ ≤ D.natDegree := natDegree_map_le
    _ = _ := minimum_fraction_pencil_gcd_degree _ r

end FractionPencil

section CubicRows

open Polynomial



private theorem minimumCubicPair_degree_le {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    (minimumCubicPair ω r).1.totalDegree ≤ 3 ∧ (minimumCubicPair ω r).2.totalDegree ≤ 3 := by
  open MvPolynomial in
  let a : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let b : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let c : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  have ha : a.IsHomogeneous 1 := isHomogeneous_X K 0
  have hb : b.IsHomogeneous 1 := isHomogeneous_X K 1
  have hc : c.IsHomogeneous 1 := isHomogeneous_X K 2
  have hp : (a^2+a*b+b^2).IsHomogeneous 2 := (ha.pow 2).add (ha.mul hb) |>.add (hb.pow 2)
  have h3 : (3 : MvPolynomial (Fin 3) K).IsHomogeneous 0 := by
    rw [← map_ofNat MvPolynomial.C]
    exact isHomogeneous_C _ _
  have hq : (a^2+a*b+b^2-3*c*(a+b-c)).IsHomogeneous 2 :=
    hp.sub ((h3.mul hc).mul ((ha.add hb).sub hc))
  have hcoord (i : Fin 4) : (cubicCoord ⟨a,b,c⟩ i).IsHomogeneous 3 := by
    fin_cases i
    · exact (hq.mul ha).add (hp.mul hc)
    · exact (hq.mul hc).add (hp.mul (hc.sub ha))
    · exact (hq.mul hb).neg.sub (hp.mul hc)
    · exact (hq.mul hc).neg.add (hp.mul (hb.sub hc))
  have h (i j : Fin 4) (k : Fin 3) :
      (cubicCoord ⟨a,b,c⟩ i + pairRoot (MvPolynomial.C ω) k*cubicCoord ⟨a,b,c⟩ j).totalDegree ≤ 3 := by
    have he : pairRoot (MvPolynomial.C ω : MvPolynomial (Fin 3) K) k =
        MvPolynomial.C (pairRoot ω k) := by simp [pairRoot]
    rw [he]
    exact ((hcoord i).add ((hcoord j).C_mul _)).totalDegree_le
  exact ⟨h _ _ _, h _ _ _⟩

private theorem natDegree_eval_affine_le {K : Type*} [CommRing K] {σ : Type*}
    (v : σ → Polynomial K) (hv : ∀ i, (v i).natDegree ≤ 1) (p : MvPolynomial σ K) :
    (MvPolynomial.eval₂Hom C v p).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.eval₂Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ => by simpa using natDegree_pow_le_of_le (s i) (hv i)).trans
      (MvPolynomial.le_totalDegree hs)))



private theorem cubicPencilCoordinate_degree_le {K : Type*} [CommRing K] (i : Fin 3) :
    (cubicPencilCoordinate (K := K) i).natDegree ≤ 1 := by
  have h (a b : K) : (C a + C b * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (natDegree_C b).le natDegree_X_le)
  fin_cases i
  · exact h 2 7
  · exact h (-3) 11
  · simpa [cubicPencilCoordinate, sub_eq_add_neg] using h 5 (-13)

private theorem minimumCubicPair_on_pencil {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    let q := MvPolynomial.eval₂Hom C cubicPencilCoordinate
    (q (minimumCubicPair ω r).1, q (minimumCubicPair ω r).2) = minimumPencilPair ω r := by
  have h := minimumRowPair_map (MvPolynomial.eval₂Hom C cubicPencilCoordinate)
    (MvPolynomial.C ω) (minimumGcdRow r)
    (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩ : Triple (MvPolynomial (Fin 3) K))
  simpa [minimumCubicPair, minimumPencilPair, cubicPencilCoordinate] using h

private theorem cubicPencil_factor_preserves_degree {K : Type*} [Field K]
    (p q : MvPolynomial (Fin 3) K) (hp : p.totalDegree ≤ 3) (hdiv : q ∣ p)
    (hfull : (MvPolynomial.eval₂Hom C cubicPencilCoordinate p).natDegree = 3) :
    (MvPolynomial.eval₂Hom C cubicPencilCoordinate q).natDegree = q.totalDegree := by
  let f := MvPolynomial.eval₂Hom (C : K →+* Polynomial K) cubicPencilCoordinate
  have degree_le (g) : (f g).natDegree ≤ g.totalDegree :=
    natDegree_eval_affine_le _ cubicPencilCoordinate_degree_le g
  obtain ⟨t, rfl⟩ := hdiv
  have hnt : f (q*t) ≠ 0 := by
    intro h
    change (f (q*t)).natDegree = 3 at hfull
    simp [h] at hfull
  have hq : f q ≠ 0 := by intro h; exact hnt (by simp [h])
  have ht : f t ≠ 0 := by intro h; exact hnt (by simp [h])
  rw [MvPolynomial.totalDegree_mul_of_isDomain (fun h => hq (by rw [h, map_zero]))
    (fun h => ht (by rw [h, map_zero]))] at hp
  change (f (q*t)).natDegree = 3 at hfull
  rw [map_mul, natDegree_mul hq ht] at hfull
  change (f q).natDegree = q.totalDegree
  have h₁ := degree_le q
  have h₂ := degree_le t
  omega

private theorem minimum_pencil_first_degree {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    (minimumPencilPair (f QuadraticAlgebra.omega) r).1.natDegree = 3 := by
  have h : (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1.map f =
      (minimumPencilPair (f QuadraticAlgebra.omega) r).1 :=
    congrArg Prod.fst (minimumPencilPair_map f QuadraticAlgebra.omega r)
  rw [← h, natDegree_map_eq_of_injective hf]
  exact (minimum_integral_pencil_degrees r).1





private theorem minimumCubicFactor_spec {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    let g := minimumCubicFactor f r
    let p := minimumCubicPair (f QuadraticAlgebra.omega) r
    g ∣ p.1 ∧ g ∣ p.2 ∧ g.totalDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  let σ := Fin 3
  let g : p2m_FourCubes_MinimumGcdTable_E →+* MvPolynomial σ K := MvPolynomial.C.comp f
  let v : Triple (MvPolynomial σ K) := ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩
  let a : MvPolynomial σ K →+* Polynomial K := MvPolynomial.eval₂Hom C cubicPencilCoordinate
  have hf0 {z : p2m_FourCubes_MinimumGcdTable_E} (hz : z ≠ 0) : f z ≠ 0 := by simpa only [map_zero] using hf.ne hz
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using hf0 (show (2 : p2m_FourCubes_MinimumGcdTable_E) ≠ 0 by decide)
  have h2 : IsUnit (2 : MvPolynomial σ K) := by
    simpa only [map_ofNat] using h2K.isUnit.map (MvPolynomial.C : K →+* MvPolynomial σ K)
  dsimp only
  cases h : (minimumGcdRow r).linePair with
  | none => simp [minimumCubicFactor, h]
  | some ij =>
    obtain ⟨i,j⟩ := ij
    let d := lineDet (mapTriple g (integralMinimumBasePoint i)) (mapTriple g (integralMinimumBasePoint j)) v
    have hd := hf0 (minimum_lines_transverse r i j h)
    obtain ⟨ha, hb⟩ := minimum_rowPair_line_dvd g h2 r i j h v (hd.isUnit.map MvPolynomial.C)
    have hfct : minimumCubicFactor f r = d := by simp only [minimumCubicFactor, h, d, g, v]
    rw [hfct]
    refine ⟨ha, hb, ?_⟩
    change d.totalDegree = 1
    have hfull : (a (minimumCubicPair (f QuadraticAlgebra.omega) r).1).natDegree = 3 :=
      congrArg (fun p : Polynomial K × Polynomial K => p.1.natDegree)
        (minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r) |>.trans
          (minimum_pencil_first_degree f hf r)
    rw [← cubicPencil_factor_preserves_degree _ _ (minimumCubicPair_degree_le _ _).1 ha hfull]
    have he : a d =
        C (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilOrigin)) +
        C (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection))*X := by
      simp only [d, lineDet, mapTriple, g, v, a, RingHom.comp_apply, map_add, map_mul, map_sub,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', pencilOrigin, pencilDirection,
        map_ofNat, map_neg]
      rw [show cubicPencilCoordinate (K := K) 0 = C 2+C 7*X from rfl,
        show cubicPencilCoordinate (K := K) 1 = C (-3)+C 11*X from rfl,
        show cubicPencilCoordinate (K := K) 2 = C 5-C 13*X from rfl]
      simp only [map_ofNat, map_neg]
      ring
    rw [he, add_comm, natDegree_add_C, natDegree_C_mul_X _ hd]

/-- Before the fifteen-variable substitution the row gcd is exactly the
line equation in a line row and is a unit in an exceptional row. -/
theorem _root_.solution {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) (g : MvPolynomial (Fin 3) K) :
    let p := minimumCubicPair (f QuadraticAlgebra.omega) r
    (g ∣ p.1 ∧ g ∣ p.2) ↔ g ∣ minimumCubicFactor f r := by
  classical
  letI : GCDMonoid (MvPolynomial (Fin 3) K) := UniqueFactorizationMonoid.toGCDMonoid _
  let p := minimumCubicPair (f QuadraticAlgebra.omega) r
  let d := minimumCubicFactor f r
  let G := gcd p.1 p.2
  obtain ⟨hdA, hdB, hddeg⟩ := minimumCubicFactor_spec f hf r
  constructor
  · rintro ⟨ha,hb⟩
    apply (dvd_gcd ha hb).trans
    change G ∣ d
    have he := minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r
    let a : MvPolynomial (Fin 3) K →+* Polynomial K := MvPolynomial.eval₂Hom C cubicPencilCoordinate
    have eA : a p.1 = (minimumPencilPair (f QuadraticAlgebra.omega) r).1 := congrArg Prod.fst he
    have eB : a p.2 = (minimumPencilPair (f QuadraticAlgebra.omega) r).2 := congrArg Prod.snd he
    have hfull : (a p.1).natDegree = 3 := by rw [eA, minimum_pencil_first_degree f hf]
    have hGdeg := cubicPencil_factor_preserves_degree p.1 G (minimumCubicPair_degree_le _ _).1
      (gcd_dvd_left _ _) hfull
    have hbound := minimum_pencil_common_degree_le f hf r (a G)
      (eA ▸ map_dvd a (gcd_dvd_left p.1 p.2)) (eB ▸ map_dvd a (gcd_dvd_right p.1 p.2))
    have hG : G ≠ 0 := by
      intro hz
      have h := (gcd_eq_zero_iff p.1 p.2).mp hz
      rw [h.1, map_zero, natDegree_zero] at hfull
      contradiction
    obtain ⟨q, hq⟩ := dvd_gcd hdA hdB
    change G = d*q at hq
    have hn := mul_ne_zero_iff.mp (hq ▸ hG)
    have hqdeg : q.totalDegree = 0 := by
      change d.totalDegree = _ at hddeg
      change (a G).natDegree = G.totalDegree at hGdeg
      rw [hGdeg, ← hddeg, hq, MvPolynomial.totalDegree_mul_of_isDomain hn.1 hn.2] at hbound
      omega
    exact ((MvPolynomial.isUnit_iff_totalDegree_of_isReduced).mpr
      ⟨isUnit_iff_ne_zero.mpr (fun hz => hn.2 (by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqdeg, hz, map_zero])),
        hqdeg⟩).dvd_mul_right.mp (hq ▸ dvd_refl G)
  · exact fun h => ⟨h.trans hdA, h.trans hdB⟩

end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

end
