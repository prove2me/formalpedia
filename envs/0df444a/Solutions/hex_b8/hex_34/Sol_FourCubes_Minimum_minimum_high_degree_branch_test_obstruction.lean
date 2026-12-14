-- Prove2me | solution 1 for FourCubes.Minimum.minimum_high_degree_branch_test_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:02:31.21839+00:00
-- url     : https://prove2.me/submissions/b2d9ab0b-b3ae-46e3-963b-b7aef421f142

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Theorems.hex_f2.hex_e0.Thm_FourCubes_Minimum_mem_minimum_table_ideal_iff
import Theorems.hex_10.hex_3b.Thm_FourCubes_Minimum_minimum_dominant_branch_denominator_open
import Theorems.hex_31.hex_88.Thm_FourCubes_Minimum_minimum_high_degree_branch_polynomial

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial













private theorem minimum_table_polynomial_eval (P : MinimumTableAmbientRing) (s : TestVariable → ℚ) :
    (minimumTablePolynomialMap P).eval s =
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
  have h : (eval s).comp minimumTablePolynomialMap.toRingHom =
      eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [minimumTablePolynomialMap]
    · intro i
      simp [minimumTablePolynomialMap]
  exact DFunLike.congr_fun h P









private theorem minimum_table_coordinate_function_field_mk (P : MinimumTableAmbientRing) :
    ((minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
      (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) :=
  minimumTableCoordinateFunctionFieldData.property P

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial





private theorem eval_table_map {σ : Type*} (a : Fin 11 × Bool → MvPolynomial σ ℚ)
    (t : σ → ℚ) (P : MinimumTableAmbientRing) :
    (aeval a P).eval t = P.eval (fun i => (a i).eval t) := by
  have h : (eval t).comp (aeval a).toRingHom = eval (fun i => (a i).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h P













private theorem minimum_dominant_branch_embedding_mk {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (Q : MinimumTableAmbientRing) :
    minimumDominantBranchEmbedding a P hdom
      (minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
        (Ideal.Quotient.mk minimumTableIdeal Q))) =
      algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
        (Ideal.Quotient.mk P (aeval a Q)) := by
  unfold minimumDominantBranchEmbedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl









end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial





/-- An equality at a fraction in the function field specializes at
any point at which that fraction's denominator is nonzero. -/
private theorem specialize_root_of_fraction {R K : Type*}
    [CommRing R] [IsDomain R] [Field K] (f : R →+* K) (p : Polynomial R) (u v : R)
    (hv : f v ≠ 0)
    (h : p.eval₂ (algebraMap R (FractionRing R))
      (algebraMap R (FractionRing R) u / algebraMap R (FractionRing R) v) = 0) :
    (p.map f).eval (f u / f v) = 0 := by
  let i := algebraMap R (FractionRing R)
  have hv₀ : v ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun hz => hv (by rw [hz,map_zero]))
  have hscale := Polynomial.scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero
    (IsFractionRing.injective R (FractionRing R)) h hv₀
  have hR : (p.scaleRoots v).eval u = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    rwa [← Polynomial.eval₂_at_apply i u,map_zero]
  have hK : (p.scaleRoots v).eval₂ f (f u) = 0 := by
    rw [Polynomial.eval₂_at_apply,hR,map_zero]
  have hval : f v * (f u / f v) = f u := by
    rw [mul_comm,div_mul_cancel₀ _ hv]
  rw [← hval,Polynomial.scaleRoots_eval₂_mul] at hK
  rw [← Polynomial.eval₂_eq_eval_map]
  exact (mul_eq_zero.mp hK).resolve_left (pow_ne_zero _ hv)



set_option maxHeartbeats 1000000 in
/-- Every rational hit on a high-degree dominant component gives a
rational root of a single polynomial in the ordinary test variables,
outside a proper closed exceptional set. The polynomial is irreducible
of degree greater than one over the ordinary test function field. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      1 < Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P))) :
    ∃ (Q : Polynomial MinimumOrdinaryPolynomial) (D : MinimumOrdinaryPolynomial),
      Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
      1 < Q.natDegree ∧ D ≠ 0 ∧
      ∀ (t : Fin n → ℚ) (s : TestVariable → ℤ), P ≤ RingHom.ker (eval t) →
        (∀ i : Fin 11 × Bool, (a i).eval t =
          (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))) →
        D.eval (fun j => (s j : ℚ)) ≠ 0 →
        ∃ z : ℚ, (Q.map (eval (fun j => (s j : ℚ)))).eval z = 0 := by
  obtain ⟨α,p,_,hpdeg,hα,hpi,hpd⟩ := minimum_high_degree_branch_polynomial a P hdom hsize hdegree
  let T := MinimumTableCoordinateRing
  let F := MinimumOrdinaryFunctionField
  let R := MinimumBranchCoordinateRing P
  let q := Ideal.Quotient.mk P
  let i := algebraMap R (FractionRing R)
  let sInc := algebraMap minimumRationalTableField F
  let f := algebraMap MinimumOrdinaryPolynomial F
  let cT := algebraMap T (FractionRing T)
  let e := minimumTableCoordinateFunctionField
  let emb := (minimumDominantBranchEmbedding a P hdom).toRingHom
  let g : MinimumTableCoordinateRing →+* R :=
    (Ideal.quotientMapₐ P (aeval a) hdom.ge).toRingHom
  let b := tableCoordinatePullback.toRingHom
  let p₀ := p.map e.symm.toRingHom
  let N := IsLocalization.integerNormalization (nonZeroDivisors T) p₀
  obtain ⟨d,hd,hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors T) p₀
  change N.map cT = d • p₀ at hN
  rw [← algebraMap_smul (FractionRing T) d p₀,Polynomial.smul_eq_C_mul] at hN
  let Q := N.map b
  have hs (k : T) : f (b k) = sInc (e (cT k)) := by
    obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective k
    exact (minimum_table_coordinate_function_field_mk G).symm
  have hb (k : T) : i (g k) = emb (e (cT k)) := by
    obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective k
    exact (minimum_dominant_branch_embedding_mk a P hdom G).symm
  have hfmap : f.comp b = (sInc.comp e.toRingHom).comp cT := RingHom.ext hs
  have hgmap : i.comp g = (emb.comp e.toRingHom).comp cT := RingHom.ext hb
  have hinv : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
    RingHom.ext e.apply_symm_apply
  have hQmap : Q.map f = Polynomial.C (f (b d))*p.map sInc := by
    change (N.map b).map f = _
    rw [Polynomial.map_map,hfmap,← Polynomial.map_map,hN,Polynomial.map_mul,Polynomial.map_C]
    change Polynomial.C (sInc (e (cT d))) *
      (p.map e.symm.toRingHom).map (sInc.comp e.toRingHom) = _
    rw [← hs,Polynomial.map_map,RingHom.comp_assoc,hinv,RingHom.comp_id]
  have hd' : f (b d) ≠ 0 := by
    rw [hs]
    exact (map_ne_zero_iff (sInc.comp e.toRingHom) (sInc.injective.comp e.injective)).mpr
      ((map_ne_zero_iff cT (IsFractionRing.injective T _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd))
  have hQirr : Irreducible (Q.map f) := by
    rwa [hQmap,irreducible_isUnit_mul (hd'.isUnit.map Polynomial.C)]
  have hQdeg : Q.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective MinimumOrdinaryPolynomial F) Q,
      hQmap,Polynomial.natDegree_C_mul hd']
    exact hpd
  have hroot : (N.map g).eval₂ i α = 0 := by
    rw [Polynomial.eval₂_map,hgmap,← Polynomial.eval₂_map,hN,Polynomial.eval₂_mul,
      show p₀ = p.map e.symm.toRingHom from rfl,Polynomial.eval₂_map,RingHom.comp_assoc,hinv,
      RingHom.comp_id,hα,mul_zero]
  obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective R α
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective v
  have hvnot : V ∉ P := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hv) (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨G,hG,hopen⟩ := minimum_dominant_branch_denominator_open a P hdom hsize V hvnot
  let D := minimumTablePolynomialMap G
  have hD : D ≠ 0 := by
    intro h
    apply hG
    apply (mem_minimum_table_ideal_iff G).mpr
    intro s
    rw [← minimum_table_polynomial_eval,show minimumTablePolynomialMap G = 0 from h,map_zero]
  refine ⟨Q,D,hQirr,hQdeg.symm ▸ hpdeg,hD,fun t s ht hhit hs => ?_⟩
  let sq := fun j => (s j : ℚ)
  let r := Ideal.Quotient.lift P (eval t) (fun _ h => ht h)
  have hvalue (H : MinimumTableAmbientRing) :
      (aeval a H).eval t = (minimumTablePolynomialMap H).eval sq := by
    rw [eval_table_map,minimum_table_polynomial_eval,
      show (fun j => (a j).eval t) = _ from funext hhit]
  have hvval : r (q V) ≠ 0 := hopen t ht (by rwa [hvalue G])
  have hmap : (eval sq).comp b = r.comp g := by
    apply RingHom.ext
    intro x
    obtain ⟨H,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hvalue H).symm
  refine ⟨r (q A)/r (q V),?_⟩
  change ((N.map b).map (eval sq)).eval _ = 0
  rw [Polynomial.map_map,hmap,← Polynomial.map_map]
  rw [← huv] at hroot
  exact specialize_root_of_fraction r (N.map g) (q A) (q V) hvval hroot

end FourCubes.Minimum

end
