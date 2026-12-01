-- Prove2me | solution 1 for APSCounting893.Main.actual_zero_fiber_resultant_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:30:15.374539+00:00
-- url     : https://prove2.me/submissions/bb3200b9-4a7a-4c65-b7f8-4666f3e03008

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Theorems.hex_86.hex_ff.Thm_APSCounting893_Main_algebraic_laurent_trailing_product
import Theorems.hex_ca.hex_dc.Thm_APSCounting893_Main_auxiliary_generic_product
import Theorems.hex_c0.hex_eb.Thm_APSCounting893_Main_field_raw_beta_points_finite
import Theorems.hex_90.hex_43.Thm_APSCounting893_Main_field_zero_fiber_residue_coverage
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.LaurentValuationData
lemma coefficient_algebra_map (K : Type) [Field K] :
    algebraMap K (AlgebraicLaurentField K) = constantEmbedding K := by
  apply RingHom.ext
  intro c
  rw [IsScalarTower.algebraMap_apply K (LaurentSeries K) (AlgebraicLaurentField K)]
  change algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
      (algebraMap K (LaurentSeries K) c) =
    algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.C c)
  congr 1
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma parameter_transcendental {K : Type} [Field K] (V : LaurentValuationData K) :
    Transcendental K V.parameter.val := by
  apply transcendental_iff_injective.mpr
  have hEq : (Polynomial.aeval V.parameter.val).toRingHom =
      V.ring.subtype.comp V.polynomialMap := by
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.aeval V.parameter.val) (Polynomial.C c) =
        V.ring.subtype (V.polynomialMap (Polynomial.C c))
      rw [Polynomial.aeval_C, coefficient_algebra_map]
      simp only [polynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · change (Polynomial.aeval V.parameter.val) Polynomial.X =
        V.ring.subtype (V.polynomialMap Polynomial.X)
      rw [Polynomial.aeval_X]
      simp only [polynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  change Function.Injective (Polynomial.aeval V.parameter.val).toRingHom
  rw [hEq]
  exact Subtype.val_injective.comp V.polynomial_map_injective
end APSCounting893.Main.LaurentValuationData
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.FieldGeometry
lemma affineLineEquations_iff
    (K : Type) [Field K] (V : LaurentValuationData K) (F : ReducedMap K) (D : LineData F)
    (z : Affine (AlgebraicLaurentField K) (F.n + (F.n + 1))) :
    (∀ i, MvPolynomial.eval₂ (V.ring.subtype.comp V.polynomialMap) z (affineLineEquations F.toRawMap D.c D.alpha i) = 0) ↔
      (∀ j : Fin (F.n + 1), z (j.natAdd F.n) =
        MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) (fun i => z (i.castAdd (F.n + 1))) (F.F j)) ∧
      (∀ j : Fin F.n, z (j.castSucc.natAdd F.n) - (LaurentValuationData.constantEmbedding K) (D.c j) * z ((Fin.last F.n).natAdd F.n) =
        (LaurentValuationData.constantEmbedding K) (D.alpha j) * V.parameter.val) := by
  have hcomp : (V.ring.subtype.comp V.polynomialMap).comp Polynomial.C = (LaurentValuationData.constantEmbedding K) := by
    apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  have hout (j : Fin (F.n + 1)) :
      MvPolynomial.eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha (j.castAdd F.n)) =
      z (j.natAdd F.n) - MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K)
        (fun i => z (i.castAdd (F.n + 1))) (F.F j) := by
    simp only [affineLineEquations, Fin.addCases_left, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, hcomp]
    rfl
  have hline (j : Fin F.n) :
      MvPolynomial.eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha (j.natAdd (F.n + 1))) =
      z (j.castSucc.natAdd F.n) - (LaurentValuationData.constantEmbedding K) (D.c j) * z ((Fin.last F.n).natAdd F.n) -
        (LaurentValuationData.constantEmbedding K) (D.alpha j) * V.parameter.val := by
    have hC (c : K) : (V.ring.subtype.comp V.polynomialMap) (Polynomial.C c) =
        LaurentValuationData.constantEmbedding K c := by
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    have hX : (V.ring.subtype.comp V.polynomialMap) Polynomial.X = V.parameter.val := by
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
    simp only [affineLineEquations, Fin.addCases_right, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul, map_mul, hC, hX]
  constructor
  · intro h
    exact ⟨fun j => sub_eq_zero.mp ((hout j).symm.trans (h _)),
      fun j => sub_eq_zero.mp ((hline j).symm.trans (h _))⟩
  · rintro ⟨ho, hl⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hout, ho, sub_self]
    · rw [hline, hl, sub_self]

end APSCounting893.Main.FieldGeometry
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.FieldGeometry
lemma raw_line_input_beta
    (K : Type) [Field K] (V : LaurentValuationData K)
    (F : ReducedMap K) (D : LineData F)
    (z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)))
    (hz : ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
      (affineLineEquations F.toRawMap D.c D.alpha i) = 0) :
    ∀ j, eval₂ (LaurentValuationData.constantEmbedding K)
        (fun i => z (i.castAdd (F.n+1))) (betaPolynomials F D.c j) =
      LaurentValuationData.constantEmbedding K (D.alpha j) * V.parameter.val := by
  obtain ⟨ho, hl⟩ := (affineLineEquations_iff K V F D z).mp hz
  intro j
  simp only [betaPolynomials, normalizationPolynomials, map_sub,
    MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [← ho j.castSucc, ← ho (Fin.last F.n)]
  exact hl j

lemma raw_line_points_finite
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : ReducedMap K) (D : LineData F) :
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Finite := by
  have hBetaFinite := APSCounting893.Main.field_raw_beta_points_finite K F D
    (AlgebraicLaurentField K) V.parameter.val V.parameter_transcendental
  rw [LaurentValuationData.coefficient_algebra_map] at hBetaFinite
  let fill : Affine (AlgebraicLaurentField K) F.n →
      Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) :=
    fun x => Fin.addCases x
      (fun j => eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j))
  apply (hBetaFinite.image fill).subset
  intro z hz
  refine ⟨(fun i => z (i.castAdd (F.n+1))), raw_line_input_beta K V F D z hz, ?_⟩
  obtain ⟨ho, hl⟩ := (affineLineEquations_iff K V F D z).mp hz
  funext j
  refine Fin.addCases (fun i => by simp [fill]) (fun i => ?_) j
  simpa only [fill, Fin.addCases_right] using (ho i).symm

lemma raw_line_points_nonempty
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : ReducedMap K) (D : LineData F) :
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Nonempty := by
  classical
  have hZero : (0 : Affine K F.n) ∈ normalization D.c '' imageClosure F.F := by
    rw [D.normalization.2.1]
    trivial
  obtain ⟨y, hy, hyZero⟩ := hZero
  have hyFiber : y ∈ zeroFiber F D.c := ⟨hy, hyZero⟩
  obtain ⟨x, w, hBeta, hw, hRes⟩ :=
    (APSCounting893.Main.field_zero_fiber_residue_coverage K V F D).2 y hyFiber
  let z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) :=
    Fin.addCases x (fun j => eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j))
  refine ⟨z, (affineLineEquations_iff K V F D z).mpr ⟨?_, ?_⟩⟩
  · intro j
    simp only [z, Fin.addCases_right, Fin.addCases_left]
  · intro j
    have h := hBeta j
    simp only [betaPolynomials, normalizationPolynomials, map_sub,
      MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at h
    simp only [z, Fin.addCases_right]
    change eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F j.castSucc) -
      LaurentValuationData.constantEmbedding K (D.c j) *
        eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F (Fin.last F.n)) = _
    exact h

lemma field_generic_line_system_finite_nonempty_proof
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : ReducedMap K) (D : LineData F) :
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Finite ∧
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Nonempty :=
  ⟨raw_line_points_finite K V F D, raw_line_points_nonempty K V F D⟩
end APSCounting893.Main.FieldGeometry
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry
open MvPolynomial
lemma fill_generic_line_point
    {K : Type} [Field K] (V : LaurentValuationData K)
    (F : ReducedMap K) (D : LineData F) (x : Fin F.n → AlgebraicLaurentField K)
    (hBeta : ∀ j, eval₂Hom (LaurentValuationData.constantEmbedding K) x (betaPolynomials F D.c j) =
      LaurentValuationData.constantEmbedding K (D.alpha j) * V.parameter.val) :
    ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap)
      (Fin.addCases x (fun j => eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j)))
      (affineLineEquations F.toRawMap D.c D.alpha i) = 0 := by
  let z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K := Fin.addCases x (fun j => eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j))
  apply (affineLineEquations_iff K V F D z).mpr
  constructor
  · intro j
    simp only [z, Fin.addCases_right, Fin.addCases_left]
  · intro j
    have h := hBeta j
    simp only [betaPolynomials, normalizationPolynomials, map_sub,
      MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C] at h
    simp only [z, Fin.addCases_right]
    change eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F j.castSucc) -
      LaurentValuationData.constantEmbedding K (D.c j) *
        eval₂Hom (LaurentValuationData.constantEmbedding K) x (F.F (Fin.last F.n)) = _
    exact h
end APSCounting893.Main.FieldGeometry
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry

lemma normalization_zero_fiber_finite {K : Type} [Field K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) : (zeroFiber F c).Finite := by
  classical
  obtain ⟨d,hd,a,ha⟩ := hc.2.2.2 (Fin.last F.n)
  let p : Polynomial K := Polynomial.X^d +
    ∑ i : Fin d,Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
      Polynomial.X^i.val
  have hTerm (i : Fin d) :
      (Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
        Polynomial.X^i.val).coeff d = 0 := by
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Nat.ne_of_lt i.isLt,Ne.symm (Nat.ne_of_lt i.isLt)]
  have hSum : (∑ i : Fin d,Polynomial.C (MvPolynomial.eval (0 : Affine K F.n) (a i)) *
      Polynomial.X^i.val).coeff d=0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [hTerm,Finset.sum_const_zero]
  have hpCoeff : p.coeff d=1 := by
    simp only [p,Polynomial.coeff_add,Polynomial.coeff_X_pow,ite_true,hSum,add_zero]
  have hp : p ≠ 0 := by
    intro hz
    simpa [hz] using hpCoeff
  have hRoot (y : Affine K (F.n+1)) (hy : y ∈ zeroFiber F c) :
      p.IsRoot (y (Fin.last F.n)) := by
    have h := ha y hy.1
    change y (Fin.last F.n)^d +
      ∑ i : Fin d,MvPolynomial.eval (normalization c y) (a i) *
        y (Fin.last F.n)^i.val = 0 at h
    rw [hy.2] at h
    simpa only [Polynomial.IsRoot,p,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] using h
  have hFiniteImage : ((fun y : Affine K (F.n+1) => y (Fin.last F.n)) ''
      zeroFiber F c).Finite := by
    apply (p.finite_setOf_isRoot hp).subset
    rintro z ⟨y,hy,rfl⟩
    exact hRoot y hy
  apply Set.Finite.of_finite_image hFiniteImage
  intro y hy z hz hlast
  funext j
  refine Fin.lastCases hlast (fun i => ?_) j
  have hY := congrFun hy.2 i
  have hZ := congrFun hz.2 i
  simp only [normalization,normalizationPolynomials,evaluate,MvPolynomial.eval_sub,
    MvPolynomial.eval_X,MvPolynomial.eval_mul,MvPolynomial.eval_C,Pi.zero_apply] at hY hZ
  exact (sub_eq_zero.mp hY).trans
    ((congrArg (fun t : K => c i*t) hlast).trans (sub_eq_zero.mp hZ).symm)

end APSCounting893.Main.FieldGeometry
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generic_line_point_residue
    {K : Type} [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K)
    (hz : ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
      (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0) :
    ∃ u : Fin (F.n+1) → V.ring,
      (∀ j, (u j).val = z (j.natAdd F.n)) ∧
      (fun j => V.residue (u j)) ∈ FieldGeometry.zeroFiber F D.c := by
  let x : Fin F.n → AlgebraicLaurentField K := fun i => z (i.castAdd (F.n+1))
  have hBeta (j : Fin F.n) :
      eval₂Hom (LaurentValuationData.constantEmbedding K) x
        (FieldGeometry.betaPolynomials F D.c j) =
      LaurentValuationData.constantEmbedding K (D.alpha j) * V.parameter.val := by
    change eval₂ (LaurentValuationData.constantEmbedding K) x
      (FieldGeometry.betaPolynomials F D.c j) = _
    exact FieldGeometry.raw_line_input_beta K V F D z hz j
  obtain ⟨u, hu, hResidue⟩ := (field_zero_fiber_residue_coverage K V F D).1 x hBeta
  obtain ⟨ho, hl⟩ := (FieldGeometry.affineLineEquations_iff K V F D z).mp hz
  refine ⟨u, ?_, hResidue⟩
  intro j
  have h := hu j
  change (u j).val = eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j) at h
  exact h.trans (ho j).symm

lemma generic_line_finite_residue_data
    {K : Type} [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (S : Finset (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K))
    (hS : (S : Set _) = {z | ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
      (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0}) :
    ∃ (Z : Finset (Affine K (F.n+1)))
      (U : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → Fin (F.n+1) → V.ring),
      (Z : Set _) = FieldGeometry.zeroFiber F D.c ∧
      (∀ z ∈ S, ∀ j, (U z j).val = z (j.natAdd F.n)) ∧
      (∀ z ∈ S, (fun j => V.residue (U z j)) ∈ Z) ∧
      (∀ y ∈ Z, ∃ z ∈ S, (fun j => V.residue (U z j)) = y) := by
  classical
  have hExist (z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) :
      ∃ u : Fin (F.n+1) → V.ring, z ∈ S →
        (∀ j, (u j).val = z (j.natAdd F.n)) ∧
        (fun j => V.residue (u j)) ∈ FieldGeometry.zeroFiber F D.c := by
    by_cases hz : z ∈ S
    · have hzRoot : ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
          (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0 := by
        change z ∈ (S : Set _) at hz
        rwa [hS] at hz
      obtain ⟨u, hu, hy⟩ := generic_line_point_residue V F D z hzRoot
      exact ⟨u, fun _ => ⟨hu, hy⟩⟩
    · exact ⟨0, fun h => False.elim (hz h)⟩
  choose U hU using hExist
  have hYFinite := FieldGeometry.normalization_zero_fiber_finite F D.c D.normalization
  let Z := hYFinite.toFinset
  have hZ : (Z : Set _) = FieldGeometry.zeroFiber F D.c := by
    ext y
    change (y ∈ hYFinite.toFinset) ↔ _
    rw [Set.Finite.mem_toFinset]
  refine ⟨Z, U, hZ, fun z hz => (hU z hz).1, ?_, ?_⟩
  · intro z hz
    change (fun j => V.residue (U z j)) ∈ hYFinite.toFinset
    rw [Set.Finite.mem_toFinset]
    exact (hU z hz).2
  · intro y hy
    have hyFiber : y ∈ FieldGeometry.zeroFiber F D.c := by
      change y ∈ (Z : Set _) at hy
      rwa [hZ] at hy
    obtain ⟨x, w, hBeta, hw, hRes⟩ := (field_zero_fiber_residue_coverage K V F D).2 y hyFiber
    let z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K :=
      Fin.addCases x (fun j => eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j))
    have hzS : z ∈ S := by
      change z ∈ (S : Set _)
      rw [hS]
      exact FieldGeometry.fill_generic_line_point V F D x hBeta
    refine ⟨z, hzS, ?_⟩
    funext j
    have hSame : U z j = w j := by
      apply Subtype.ext
      rw [(hU z hzS).1 j]
      simp only [z, Fin.addCases_right]
      have h := hw j
      change (w j).val = eval₂ (LaurentValuationData.constantEmbedding K) x (F.F j) at h
      exact h.symm
    rw [hSame]
    exact congrFun hRes j
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_integral_polynomial_underlying {K : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (x : Fin n → D.ring)
    (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.eval₂ D.coefficient x f).val =
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) (fun j => (x j).val) f := by
  change D.ring.subtype (MvPolynomial.eval₂ D.coefficient x f) = _
  rw [MvPolynomial.eval₂_comp_left]
  rfl

lemma laurent_integral_polynomial_residue {K : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (x : Fin n → D.ring)
    (f : MvPolynomial (Fin n) K) :
    D.residue (MvPolynomial.eval₂ D.coefficient x f) =
      MvPolynomial.eval (fun j => D.residue (x j)) f := by
  rw [MvPolynomial.eval₂_comp_left]
  have hC : D.residue.comp D.coefficient = RingHom.id K := RingHom.ext D.residue_coefficient
  rw [hC]
  rfl

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma block_zero_linear_sum {R : Type} [CommRing R] (a b : ℕ)
    (lam : Fin b → R) (z : Fin (a+b) → R) :
    (∑ j : Fin (a+b), Fin.addCases (fun _ : Fin a => (0 : R)) lam j * z j) =
      ∑ j : Fin b, lam j * z (j.natAdd a) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]

lemma integral_output_linear_form_underlying
    {K : Type} [Field K] (V : LaurentValuationData K) (a b : ℕ)
    (lam : Fin b → K) (z : Fin (a+b) → AlgebraicLaurentField K)
    (u : Fin b → V.ring) (hu : ∀ j, (u j).val = z (j.natAdd a)) :
    (∑ j : Fin b, V.coefficient (lam j) * u j).val =
      ∑ j : Fin (a+b),
        Fin.addCases (fun _ : Fin a => (0 : AlgebraicLaurentField K))
          (fun j => LaurentValuationData.constantEmbedding K (lam j)) j * z j := by
  rw [block_zero_linear_sum]
  change V.ring.subtype (∑ j : Fin b, V.coefficient (lam j) * u j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  change (V.coefficient (lam j)).val * (u j).val = _
  rw [V.coefficient_val, hu]

lemma integral_output_linear_form_residue
    {K : Type} [Field K] (V : LaurentValuationData K) (b : ℕ)
    (lam : Fin b → K) (u : Fin b → V.ring) :
    V.residue (∑ j : Fin b, V.coefficient (lam j) * u j) =
      ∑ j : Fin b, lam j * V.residue (u j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul, V.residue_coefficient]
end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

lemma specializeParameters_monomial {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (e : Fin (s + (k + 1)) →₀ ℕ) (a : ℚ) :
    specializeParameters theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (algebraMap ℚ K a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [specializeParameters, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma specializeParameters_coefficientIn {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) :
    specializeParameters theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (specializeParameters theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, specializeParameters, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, specializeParameters_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [specializeParameters_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [specializeParameters]

lemma totalDegree_eval₂_linear {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  simpa [Finsupp.sum_fintype] using (le_totalDegree he)

lemma specializeParameters_trailingCoefficient {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ)
    (hp : specializeParameters theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    specializeParameters theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (specializeParameters theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, specializeParameters] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, specializeParameters_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← specializeParameters_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, specializeParameters]

lemma specialization_nonzero_witness {s k : ℕ}
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : MvPolynomial (Fin s) ℚ,
      A ≠ 0 ∧ A.totalDegree ≤ p.totalDegree ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        eval₂ (algebraMap ℚ K) theta A ≠ 0 → specializeParameters theta p ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (s + (k + 1)) → ℚ, eval x p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  let z : Fin (k + 1) → ℚ := fun i => x (i.natAdd s)
  let freeze : MvPolynomial (Fin (s + (k + 1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    eval₂Hom C (Fin.addCases X (fun i => C (z i)))
  have commute (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K) :
      (eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i))).comp
          (eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.addCases (fun i => C (theta i)) X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [freeze]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [freeze]
      · intro j; simp [freeze]
  refine ⟨freeze p, ?_, ?_, ?_⟩
  · intro h
    have hcomp : (eval₂Hom (RingHom.id ℚ) (fun i => x (i.castAdd (k + 1)))).comp freeze =
        eval₂Hom (RingHom.id ℚ) x := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [freeze]
        · intro j; simp [freeze, z]
    apply hx
    change (eval₂Hom (RingHom.id ℚ) x) p = 0
    rw [← hcomp, RingHom.comp_apply, h, map_zero]
  · apply totalDegree_eval₂_linear (RingHom.id ℚ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · intro K _ _ theta hA hz
    apply hA
    change (eval₂Hom (algebraMap ℚ K) theta) (freeze p) = 0
    rw [← RingHom.comp_apply, commute K theta, RingHom.comp_apply]
    change (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i)))
      (specializeParameters theta p) = 0
    rw [hz, map_zero]

lemma nestedTrailing_specialization_aux {s k : ℕ}
    (order : List (Fin (k + 1)))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : Fin order.length → MvPolynomial (Fin s) ℚ,
      (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ p.totalDegree) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        (∀ i, eval₂ (algebraMap ℚ K) theta (A i) ≠ 0) →
        specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) p) =
          nestedTrailing order (specializeParameters theta p) := by
  classical
  induction order generalizing p with
  | nil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro K _ _ theta h
      rfl
  | cons v order ih =>
    let q := trailingCoefficient (v.natAdd s) p
    have hq : q ≠ 0 := trailingCoefficient_ne_zero _ _ hp
    obtain ⟨a, ha, had, haw⟩ := specialization_nonzero_witness q hq
    obtain ⟨B, hB, hBw⟩ := ih q hq
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro ha (had.trans (trailingCoefficient_totalDegree_le _ _))
      · simpa using And.intro (hB j).1
          ((hB j).2.trans (trailingCoefficient_totalDegree_le _ _))
    · intro K _ _ theta hA
      have hqa : specializeParameters theta q ≠ 0 := haw K theta (by simpa using hA 0)
      have htc := specializeParameters_trailingCoefficient theta v p hqa
      have htail : ∀ i, eval₂ (algebraMap ℚ K) theta (B i) ≠ 0 := by
        intro i; simpa using hA i.succ
      have hrec := hBw K theta htail
      change specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) q) =
        nestedTrailing order (trailingCoefficient v (specializeParameters theta p))
      rw [← htc]
      exact hrec

end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def splitVariable {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) : Polynomial (MvPolynomial (Fin n) K) :=
  ∑ e ∈ p.support, Polynomial.monomial (e v) (MvPolynomial.monomial (e.erase v) (p.coeff e))

lemma splitVariable_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    splitVariable v (0 : MvPolynomial (Fin n) K) = 0 := by simp [splitVariable]

lemma splitVariable_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (e : Fin n →₀ ℕ) (a : K) :
    splitVariable v (monomial e a) = Polynomial.monomial (e v) (monomial (e.erase v) a) := by
  classical
  by_cases ha : a = 0
  · simp [ha, splitVariable_zero]
  · simp [splitVariable, support_monomial, ha]

lemma splitVariable_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p + q) = splitVariable v p + splitVariable v q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) =
      Finsupp.sum (AddMonoidAlgebra.coeff p) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) +
      Finsupp.sum (AddMonoidAlgebra.coeff q) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a))
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; simp
  · intro e a b; simp

lemma splitVariable_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p * q) = splitVariable v p * splitVariable v q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp only [add_mul, splitVariable_add, hp, hr]
  | monomial e a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => simp only [mul_add, splitVariable_add, hq, hr]
    | monomial f b =>
      rw [monomial_mul, splitVariable_monomial, splitVariable_monomial, splitVariable_monomial,
        Polynomial.monomial_mul_monomial, monomial_mul]
      simp only [Finsupp.add_apply, Finsupp.erase_add]

lemma splitVariable_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ) :
    (splitVariable v p).coeff k = coefficientIn v k p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.coeff_add, hp, hq, coefficientIn_add]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.coeff_monomial, coefficientIn_monomial]
    have he : e.erase v = e - Finsupp.single v (e v) := by
      ext i
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]
    split_ifs with h
    · rw [h] at he
      rw [he]
    · rfl

lemma splitVariable_eval {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval (X v) (splitVariable v p) = p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.eval_add, hp, hq]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.eval_monomial]
    rw [X_pow_eq_monomial, monomial_mul, mul_one]
    rw [Finsupp.erase_add_single]

lemma splitVariable_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) : splitVariable v p ≠ 0 := by
  intro h
  have hh := splitVariable_eval v p
  rw [h, Polynomial.eval_zero] at hh
  exact hp hh.symm

end APSCounting893.Main
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def splitBivariate {K : Type} [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun j => if j = 0 then Polynomial.X else Polynomial.C Polynomial.X)

noncomputable def bivariateOther {K : Type} [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = 0 then 0 else Polynomial.X)

lemma splitBivariate_monomial {K : Type} [CommRing K] (e : Fin 2 →₀ ℕ) (a : K) :
    splitBivariate (monomial e a) = Polynomial.monomial (e 0) (Polynomial.monomial (e 1) a) := by
  change MvPolynomial.eval₂ _ _ (monomial e a) = _
  rw [MvPolynomial.eval₂_monomial, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [RingHom.comp_apply, ite_true, ite_false, one_ne_zero]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow]
  ring

lemma bivariateOther_monomial {K : Type} [CommRing K] (e : Fin 2 →₀ ℕ) (a : K) :
    bivariateOther (monomial e a) = if e 0 = 0 then Polynomial.monomial (e 1) a else 0 := by
  change MvPolynomial.eval₂ _ _ (monomial e a) = _
  rw [MvPolynomial.eval₂_monomial, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [ite_true, ite_false, one_ne_zero]
  by_cases h : e 0 = 0
  · simp only [h, pow_zero, one_mul, ite_true]
    exact Polynomial.C_mul_X_pow_eq_monomial
  · simp [h, zero_pow h]

lemma splitBivariate_coeff {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    (splitBivariate p).coeff k = bivariateOther (coefficientIn 0 k p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, coefficientIn_add, map_add, hp, hq]
  | monomial e a =>
    rw [splitBivariate_monomial, Polynomial.coeff_monomial, coefficientIn_monomial]
    by_cases h : e 0 = k
    · simp [h, bivariateOther_monomial, Finsupp.tsub_apply, Finsupp.single_apply]
    · simp only [h, Ne.symm h, ite_false, map_zero]

noncomputable def unsplitBivariate {K : Type} [CommRing K] :
    Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)

lemma unsplit_splitBivariate {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    unsplitBivariate (splitBivariate p) = p := by
  have hh : (unsplitBivariate (K := K)).comp splitBivariate = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [unsplitBivariate, splitBivariate]
    · intro j
      fin_cases j <;> simp [unsplitBivariate, splitBivariate]
  exact RingHom.congr_fun hh p

lemma splitBivariate_injective {K : Type} [CommRing K] :
    Function.Injective (splitBivariate (K := K)) := by
  intro p q hpq
  rw [← unsplit_splitBivariate p, ← unsplit_splitBivariate q, hpq]

end APSCounting893.Main
end Component_11

section Component_12

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma trailingCoefficient_eq_split {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    trailingCoefficient v p = (splitVariable v p).trailingCoeff := by
  classical
  by_cases hp : p = 0
  · subst p
    simp [trailingCoefficient, splitVariable_zero]
  · have hsplit := splitVariable_ne_zero v p hp
    rw [Polynomial.trailingCoeff]
    rw [splitVariable_coeff]
    apply trailingCoefficient_eq_of_min
    · rw [← splitVariable_coeff]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hsplit
    · intro j hj
      rw [← splitVariable_coeff]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj

lemma trailingCoefficient_mul {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    trailingCoefficient v (p * q) = trailingCoefficient v p * trailingCoefficient v q := by
  rw [trailingCoefficient_eq_split, splitVariable_mul, Polynomial.trailingCoeff_mul,
    ← trailingCoefficient_eq_split, ← trailingCoefficient_eq_split]

lemma splitVariable_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : splitVariable v (C a) = Polynomial.C (C a) := by
  change splitVariable v (monomial 0 a) = _
  rw [splitVariable_monomial]
  simp

lemma trailingCoefficient_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : trailingCoefficient v (C a) = C a := by
  rw [trailingCoefficient_eq_split, splitVariable_C]
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C]

noncomputable def trailingCoefficientHom {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) : MvPolynomial (Fin n) K →* MvPolynomial (Fin n) K where
  toFun := trailingCoefficient v
  map_one' := by simpa using trailingCoefficient_C v (1 : K)
  map_mul' := trailingCoefficient_mul v

lemma trailingCoefficient_pow {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    trailingCoefficient v (p ^ m) = trailingCoefficient v p ^ m :=
  (trailingCoefficientHom v).map_pow p m

lemma trailingCoefficient_prod {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    {ι : Type} (v : Fin n) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    trailingCoefficient v (∏ i ∈ s, p i) = ∏ i ∈ s, trailingCoefficient v (p i) :=
  map_prod (trailingCoefficientHom v) p s

end APSCounting893.Main
end Component_12

section Component_13

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v 0 (p * q) = coefficientIn v 0 p * coefficientIn v 0 q := by
  rw [← splitVariable_coeff, splitVariable_mul, Polynomial.mul_coeff_zero,
    splitVariable_coeff, splitVariable_coeff]

lemma coefficientIn_zero_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : coefficientIn v 0 (C a) = C a := by
  rw [← splitVariable_coeff, splitVariable_C, Polynomial.coeff_C_zero]

lemma coefficientIn_neg {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (-p) = -coefficientIn v k p := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_neg]
  split_ifs <;> simp

lemma coefficientIn_sub {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p - q) = coefficientIn v k p - coefficientIn v k q := by
  rw [sub_eq_add_neg, coefficientIn_add, coefficientIn_neg, sub_eq_add_neg]

lemma coefficientIn_zero_X {K : Type} [CommRing K] {n : ℕ}
    (v j : Fin n) : coefficientIn v 0 (X j : MvPolynomial (Fin n) K) =
      if j = v then 0 else X j := by
  classical
  change coefficientIn v 0 (monomial (Finsupp.single j 1) (1 : K)) = _
  rw [coefficientIn_monomial]
  by_cases hj : j = v
  · subst j; simp
  · simp [Finsupp.single_apply, hj, Ne.symm hj]
    rfl

lemma coefficientIn_zero_pow {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    coefficientIn v 0 (p ^ m) = coefficientIn v 0 p ^ m := by
  induction m with
  | zero => simpa using coefficientIn_zero_C v (1 : K)
  | succ m ih => rw [pow_succ, coefficientIn_zero_mul, ih, pow_succ]

lemma trailingCoefficient_eq_of_zero_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : coefficientIn v 0 p ≠ 0) :
    trailingCoefficient v p = coefficientIn v 0 p :=
  trailingCoefficient_eq_of_min v p 0 hp (fun j hj => False.elim (Nat.not_lt_zero j hj))

end APSCounting893.Main
end Component_13

section Component_14

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientZeroHom {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K where
  toFun := coefficientIn v 0
  map_zero' := coefficientIn_zero _ _
  map_one' := coefficientIn_zero_C v 1
  map_add' := coefficientIn_add v 0
  map_mul' := coefficientIn_zero_mul v

lemma bivariateOther_recover {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (bivariateOther p) = coefficientIn 0 0 p := by
  have hh : (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (1 : Fin 2))).comp bivariateOther =
      coefficientZeroHom (K := K) 0 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, bivariateOther, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (coefficientIn_zero_C _ _).symm
    · intro j
      fin_cases j <;> simp [bivariateOther, coefficientZeroHom, coefficientIn_zero_X]
  exact RingHom.congr_fun hh p

lemma coefficientIn_zero_idempotent {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v 0 (coefficientIn v k p) = coefficientIn v k p := by
  ext e
  simp only [coefficientIn_coeff, Finsupp.single_zero, add_zero]
  split_ifs <;> rfl

lemma bivariateOther_coefficient_ne_zero {K : Type} [CommRing K]
    (k : ℕ) (p : MvPolynomial (Fin 2) K) (hp : coefficientIn 0 k p ≠ 0) :
    bivariateOther (coefficientIn 0 k p) ≠ 0 := by
  intro hz
  have hh := bivariateOther_recover (coefficientIn 0 k p)
  rw [hz, Polynomial.eval₂_zero, coefficientIn_zero_idempotent] at hh
  exact hp hh.symm

lemma bivariate_trailingCoeff {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    (splitBivariate p).trailingCoeff = bivariateOther (trailingCoefficient 0 p) := by
  classical
  by_cases hp : p = 0
  · simp [hp, trailingCoefficient]
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let k := (p.support.image (fun e => e 0)).min' (hs.image _)
  have hcoef : coefficientIn 0 k p ≠ 0 := by
    apply (coefficientIn_ne_zero_iff 0 k p).mpr
    exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))
  have hsplit : splitBivariate p ≠ 0 := fun hz => hp (splitBivariate_injective (by simpa using hz))
  have hcoeff : (splitBivariate p).coeff k ≠ 0 := by
    rw [splitBivariate_coeff]
    exact bivariateOther_coefficient_ne_zero k p hcoef
  have hlower : ∀ j < k, (splitBivariate p).coeff j = 0 := by
    intro j hj
    rw [splitBivariate_coeff]
    have hz : coefficientIn 0 j p = 0 := by
      by_contra hn
      obtain ⟨e, he, hev⟩ := (coefficientIn_ne_zero_iff 0 j p).mp hn
      have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hev⟩)
      omega
    rw [hz, map_zero]
  have hdeg : (splitBivariate p).natTrailingDegree = k :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hcoeff)
      (Polynomial.le_natTrailingDegree hsplit hlower)
  rw [Polynomial.trailingCoeff, hdeg, splitBivariate_coeff]
  rw [trailingCoefficient, dif_pos hs]

end APSCounting893.Main
end Component_14

section Component_15

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

lemma polynomial_trailingCoeff_map_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).trailingCoeff = f p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_zero]
  have hm : (p.map f).coeff p.natTrailingDegree ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (hf (h.trans f.map_zero.symm))
  have hp' : p.map f ≠ 0 := fun h => hm (by simp [h])
  have hd : (p.map f).natTrailingDegree = p.natTrailingDegree :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hm)
      (Polynomial.le_natTrailingDegree hp' (fun j hj => by
        rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]))
  rw [Polynomial.trailingCoeff, hd, Polynomial.coeff_map]
  rfl

end APSCounting893.Main
end Component_15

section Component_16

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma splitVariable_X {K : Type} [CommRing K] {n : ℕ} (v j : Fin n) :
    splitVariable v (MvPolynomial.X j : MvPolynomial (Fin n) K) =
      if j = v then Polynomial.X else Polynomial.C (MvPolynomial.X j) := by
  classical
  change splitVariable v (monomial (Finsupp.single j 1) (1 : K)) = _
  rw [splitVariable_monomial]
  by_cases hj : j = v
  · subst j
    simp
    exact Polynomial.monomial_one_one_eq_X
  · simp [hj, Ne.symm hj, Finsupp.single_apply]
    rfl

noncomputable def splitVariableRingHom {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K) where
  toFun := splitVariable v
  map_zero' := splitVariable_zero v
  map_one' := by simpa using splitVariable_C v (1 : K)
  map_add' := splitVariable_add v
  map_mul' := splitVariable_mul v

lemma splitVariable_fin_zero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) K) :
    splitVariable 0 p = Polynomial.map (MvPolynomial.rename Fin.succ).toRingHom
      (MvPolynomial.finSuccEquiv K n p) := by
  have hh : (splitVariableRingHom (K := K) (0 : Fin (n+1))) =
      (Polynomial.mapRingHom (MvPolynomial.rename Fin.succ).toRingHom).comp (MvPolynomial.finSuccEquiv K n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitVariable 0 (MvPolynomial.C c) = _
      rw [splitVariable_C]
      have hc : MvPolynomial.finSuccEquiv K n (MvPolynomial.C c) =
          Polynomial.C (MvPolynomial.C c) := (MvPolynomial.finSuccEquiv K n).commutes c
      change Polynomial.C (MvPolynomial.C c) = Polynomial.map _ (MvPolynomial.finSuccEquiv K n (MvPolynomial.C c))
      rw [hc, Polynomial.map_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.C c))
      rw [MvPolynomial.rename_C]
    · intro j
      change splitVariable 0 (MvPolynomial.X j) = _
      rw [splitVariable_X]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun hh p

lemma trailingCoefficient_fin_zero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) K) :
    trailingCoefficient 0 p = MvPolynomial.rename Fin.succ (MvPolynomial.finSuccEquiv K n p).trailingCoeff := by
  rw [trailingCoefficient_eq_split, splitVariable_fin_zero,
    polynomial_trailingCoeff_map_injective _ (MvPolynomial.rename_injective _ (Fin.succ_injective n))]
  rfl

end APSCounting893.Main
end Component_16

section Component_17

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma splitVariable_rename_succ {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    splitVariable v.succ (MvPolynomial.rename Fin.succ p) =
      Polynomial.map (MvPolynomial.rename Fin.succ).toRingHom (splitVariable v p) := by
  have hh : (splitVariableRingHom (K := K) v.succ).comp (MvPolynomial.rename Fin.succ).toRingHom =
      (Polynomial.mapRingHom (MvPolynomial.rename Fin.succ).toRingHom).comp (splitVariableRingHom v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitVariable v.succ (MvPolynomial.rename Fin.succ (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C, splitVariable_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.map _ (splitVariable v (MvPolynomial.C c))
      rw [splitVariable_C, Polynomial.map_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.C c))
      rw [MvPolynomial.rename_C]
    · intro j
      change splitVariable v.succ (MvPolynomial.rename Fin.succ (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X, splitVariable_X]
      change (if j.succ = v.succ then Polynomial.X else Polynomial.C (MvPolynomial.X j.succ)) =
        Polynomial.map _ (splitVariable v (MvPolynomial.X j))
      rw [splitVariable_X]
      simp only [Fin.succ_inj]
      by_cases hj : j = v
      · simp [hj]
      · simp [hj]
  exact RingHom.congr_fun hh p

lemma trailingCoefficient_rename_succ {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    trailingCoefficient v.succ (MvPolynomial.rename Fin.succ p) =
      MvPolynomial.rename Fin.succ (trailingCoefficient v p) := by
  rw [trailingCoefficient_eq_split, splitVariable_rename_succ,
    polynomial_trailingCoeff_map_injective _ (MvPolynomial.rename_injective _ (Fin.succ_injective n)),
    ← trailingCoefficient_eq_split]
  rfl

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
noncomputable def bivariateParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) : MvPolynomial (Fin 2) K →+* Polynomial E :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (phi.comp Polynomial.C))
    (fun j => if j = 0 then Polynomial.C (phi Polynomial.X) else Polynomial.X)

lemma bivariateParameter_split_swap {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (p : MvPolynomial (Fin 2) K) :
    bivariateParameter phi p =
      Polynomial.map phi (splitBivariate
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p)) := by
  have h : bivariateParameter phi =
      (Polynomial.mapRingHom phi).comp
        ((splitBivariate (K := K)).comp
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change bivariateParameter phi (C c) =
        Polynomial.map phi (splitBivariate (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (C c)))
      simp [bivariateParameter, splitBivariate]
    · intro j
      change bivariateParameter phi (X j) =
        Polynomial.map phi (splitBivariate (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (X j)))
      fin_cases j <;> simp [bivariateParameter, splitBivariate]
  exact RingHom.congr_fun h p

lemma bivariateParameter_injective {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi) :
    Function.Injective (bivariateParameter phi) := by
  intro p q hpq
  apply MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1) (Equiv.swap _ _).injective
  apply splitBivariate_injective
  apply Polynomial.map_injective phi hPhi
  rw [← bivariateParameter_split_swap, ← bivariateParameter_split_swap, hpq]

noncomputable def threeVariableParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (phi.comp Polynomial.C))
    (fun j => if j = 0 then MvPolynomial.X 0 else
      if j = 1 then MvPolynomial.C (phi Polynomial.X) else MvPolynomial.X 1)

lemma split_threeVariableParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (p : MvPolynomial (Fin 3) K) :
    splitBivariate (threeVariableParameter phi p) =
      Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 p) := by
  have h : (splitBivariate (K := E)).comp (threeVariableParameter phi) =
      (Polynomial.mapRingHom (bivariateParameter phi)).comp (MvPolynomial.finSuccEquiv K 2).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitBivariate (threeVariableParameter phi (C c)) =
        Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 (C c))
      have hc : MvPolynomial.finSuccEquiv K 2 (C c) = Polynomial.C (C c) :=
        (MvPolynomial.finSuccEquiv K 2).commutes c
      rw [hc]
      simp [threeVariableParameter, splitBivariate, bivariateParameter]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [threeVariableParameter, splitBivariate, bivariateParameter, MvPolynomial.finSuccEquiv_X_zero]
      · change splitBivariate (threeVariableParameter phi (X i.succ)) =
          Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 (X i.succ))
        rw [MvPolynomial.finSuccEquiv_X_succ]
        fin_cases i <;> simp [threeVariableParameter, splitBivariate, bivariateParameter]
  exact RingHom.congr_fun h p

lemma threeVariableParameter_injective {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi) :
    Function.Injective (threeVariableParameter phi) := by
  intro p q hpq
  apply (MvPolynomial.finSuccEquiv K 2).injective
  apply Polynomial.map_injective (bivariateParameter phi) (bivariateParameter_injective phi hPhi)
  rw [← split_threeVariableParameter, ← split_threeVariableParameter, hpq]

lemma threeVariableParameter_trailing {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (p : MvPolynomial (Fin 3) K) :
    bivariateOther (trailingCoefficient 0 (threeVariableParameter phi p)) =
      bivariateParameter phi (MvPolynomial.finSuccEquiv K 2 p).trailingCoeff := by
  rw [← bivariate_trailingCoeff, split_threeVariableParameter,
    polynomial_trailingCoeff_map_injective _ (bivariateParameter_injective phi hPhi)]

noncomputable def epsilonFormalOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
  (MvPolynomial.finSuccEquiv K 3 R).trailingCoeff

noncomputable def wFormalOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 2) K :=
  (MvPolynomial.finSuccEquiv K 2 (epsilonFormalOver R)).trailingCoeff

noncomputable def epsilonParameterHom {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) :
    MvPolynomial (Fin 4) K →+* Polynomial (MvPolynomial (Fin 2) E) :=
  (Polynomial.mapRingHom (threeVariableParameter phi)).comp (MvPolynomial.finSuccEquiv K 3).toRingHom

lemma epsilonParameterHom_trailingCoeff {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (R : MvPolynomial (Fin 4) K) :
    (epsilonParameterHom phi R).trailingCoeff =
      threeVariableParameter phi (epsilonFormalOver R) := by
  change (Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 R)).trailingCoeff = _
  rw [polynomial_trailingCoeff_map_injective _ (threeVariableParameter_injective phi hPhi)]
  rfl

lemma epsilon_w_parameter_extraction {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (R : MvPolynomial (Fin 4) K) :
    bivariateOther (trailingCoefficient 0 (epsilonParameterHom phi R).trailingCoeff) =
      bivariateParameter phi (wFormalOver R) := by
  rw [epsilonParameterHom_trailingCoeff phi hPhi, threeVariableParameter_trailing phi hPhi]
  rfl

lemma epsilonParameterHom_C {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (c : K) :
    epsilonParameterHom phi (C c) = Polynomial.C (C (phi (Polynomial.C c))) := by
  change Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 (C c)) = _
  rw [show MvPolynomial.finSuccEquiv K 3 (C c) = Polynomial.C (C c) from
    (MvPolynomial.finSuccEquiv K 3).commutes c, Polynomial.map_C]
  simp [threeVariableParameter]

lemma epsilonParameterHom_X {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (j : Fin 4) :
    epsilonParameterHom phi (X j) =
      if j = 0 then Polynomial.X else
      if j = 1 then Polynomial.C (X 0) else
      if j = 2 then Polynomial.C (C (phi Polynomial.X)) else Polynomial.C (X 1) := by
  change Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 (X j)) = _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [MvPolynomial.finSuccEquiv_X_zero]
  · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    fin_cases i <;> simp [threeVariableParameter]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
noncomputable def resultantCriterionOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
    (nestedTrailing [0,1,2] R)

lemma formal_w_coefficient_eq {K : Type} [CommRing K] (R : MvPolynomial (Fin 4) K) : trailingCoefficient (1 : Fin 4) (trailingCoefficient 0 R) =
    MvPolynomial.rename Fin.succ (MvPolynomial.rename Fin.succ (wFormalOver R)) := by
  calc
    trailingCoefficient (1 : Fin 4) (trailingCoefficient 0 R) =
        trailingCoefficient (0 : Fin 3).succ (MvPolynomial.rename Fin.succ (epsilonFormalOver R)) := by
      rw [trailingCoefficient_fin_zero]
      rfl
    _ = MvPolynomial.rename Fin.succ (trailingCoefficient 0 (epsilonFormalOver R)) :=
      trailingCoefficient_rename_succ (0 : Fin 3) (epsilonFormalOver R)
    _ = MvPolynomial.rename Fin.succ (MvPolynomial.rename Fin.succ (wFormalOver R)) := by
      exact congrArg (MvPolynomial.rename Fin.succ) (trailingCoefficient_fin_zero (epsilonFormalOver R))

lemma formal_t_coefficient_eq {K : Type} [CommRing K] (R : MvPolynomial (Fin 4) K) : trailingCoefficient (2 : Fin 4) (trailingCoefficient 1 (trailingCoefficient 0 R)) =
    MvPolynomial.rename Fin.succ (MvPolynomial.rename Fin.succ (trailingCoefficient 0 (wFormalOver R))) := by
  rw [formal_w_coefficient_eq]
  calc
    trailingCoefficient (2 : Fin 4) (MvPolynomial.rename Fin.succ (MvPolynomial.rename Fin.succ (wFormalOver R))) =
        MvPolynomial.rename Fin.succ (trailingCoefficient (1 : Fin 3) (MvPolynomial.rename Fin.succ (wFormalOver R))) :=
      trailingCoefficient_rename_succ (1 : Fin 3) (MvPolynomial.rename Fin.succ (wFormalOver R))
    _ = _ := congrArg (MvPolynomial.rename Fin.succ)
      (trailingCoefficient_rename_succ (0 : Fin 2) (wFormalOver R))

lemma generic_resultantCriterion_eq_formal {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) :
    resultantCriterionOver R = bivariateOther (trailingCoefficient 0 (wFormalOver R)) := by

  unfold resultantCriterionOver nestedTrailing
  simp only [List.foldl_cons, List.foldl_nil]
  rw [formal_t_coefficient_eq]
  change MvPolynomial.eval₂ Polynomial.C (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
    (MvPolynomial.rename Fin.succ (MvPolynomial.rename Fin.succ (trailingCoefficient 0 (wFormalOver R)))) = _
  rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename]
  have hFun :
      ((fun i : Fin 4 => if i = 3 then (Polynomial.X : Polynomial K) else 0) ∘
        (Fin.succ : Fin 3 → Fin 4)) ∘ (Fin.succ : Fin 2 → Fin 3) =
      (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X) := by
    funext i
    fin_cases i <;> simp [Function.comp_def]
  rw [hFun]
  generalize hP : trailingCoefficient 0 (wFormalOver R) = p
  rfl

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma positive_product_regroup_on {α β R : Type} [CommMonoid R]
    (s : Finset α) (t : Finset β) (r : α → β)
    (hMaps : ∀ x ∈ s, r x ∈ t) (hSurj : ∀ y ∈ t, ∃ x ∈ s, r x = y)
    (μ : α → ℕ) (hμ : ∀ x ∈ s, 0 < μ x) (f : β → R) :
    ∃ M : β → ℕ, (∀ y ∈ t, 0 < M y) ∧
      (∏ x ∈ s, f (r x) ^ μ x) = ∏ y ∈ t, f y ^ M y := by
  classical
  let M : β → ℕ := fun y => ∑ x ∈ s.filter (fun x => r x = y), μ x
  refine ⟨M, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hSurj y hy
    exact lt_of_lt_of_le (hμ x hx) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hx, hxy⟩))
  · symm
    calc
      ∏ y ∈ t, f y ^ M y = ∏ y ∈ t, ∏ x ∈ s.filter (fun x => r x = y), f (r x) ^ μ x := by
        apply Finset.prod_congr rfl
        intro y hy
        rw [show M y = ∑ x ∈ s.filter (fun x => r x = y), μ x from rfl,
          ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = ∏ x ∈ s, f (r x) ^ μ x := Finset.prod_fiberwise_of_maps_to hMaps _
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma actual_zero_fiber_resultant_product_proof
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    ∃ (Z : Finset (Affine K (F.n+1))) (M : Affine K (F.n+1) → ℕ) (a : K),
      (Z : Set _) = FieldGeometry.zeroFiber F D.c ∧ a ≠ 0 ∧
      (∀ y ∈ Z, 0 < M y) ∧
      resultantCriterionOver (auxiliaryResultant F.F D.c D.alpha lam d) =
        Polynomial.C a * ∏ y ∈ Z,
          (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * y j)) ^ M y := by
  classical
  obtain ⟨V, hV⟩ := algebraic_laurent_trailing_product K
  obtain ⟨S, mu, c, hc, hSNonempty, hS, hMu, hProduct⟩ :=
    auxiliary_generic_product K V F D lam d hd hDegree
  obtain ⟨Z, U, hZ, hU, hMaps, hSurj⟩ := generic_line_finite_residue_data V F D S hS
  let uLin : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → V.ring :=
    fun z => ∑ j : Fin (F.n+1), V.coefficient (lam j) * U z j
  have hVal (z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) (hz : z ∈ S) :
      (uLin z).val = ∑ j : Fin (F.n+1),
        LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n) := by
    have h := integral_output_linear_form_underlying V F.n (F.n+1) lam z (U z) (hU z hz)
    rw [block_zero_linear_sum] at h
    exact h
  let p := wFormalOver (auxiliaryResultant F.F D.c D.alpha lam d)
  have hFactor :
      eval₂Hom (Polynomial.C.comp (LaurentValuationData.constantEmbedding K))
        (fun j : Fin 2 => if j = 0 then Polynomial.C V.parameter.val else Polynomial.X) p =
      Polynomial.C c * ∏ z ∈ S, (Polynomial.X - Polynomial.C (uLin z).val) ^ mu z := by
    calc
      _ = Polynomial.C c * ∏ z ∈ S,
          (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1),
            LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n))) ^ mu z := hProduct
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro z hz
        rw [hVal z hz]
  obtain ⟨a, ha, hTC⟩ := hV _ p c hc S uLin mu hFactor
  have hRes (z : Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) :
      V.residue (uLin z) = ∑ j : Fin (F.n+1), lam j * V.residue (U z j) :=
    integral_output_linear_form_residue V (F.n+1) lam (U z)
  simp only [hRes] at hTC
  let r : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → Affine K (F.n+1) :=
    fun z j => V.residue (U z j)
  let factor : Affine K (F.n+1) → Polynomial K :=
    fun y => Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * y j)
  obtain ⟨M, hM, hRegroup⟩ :=
    positive_product_regroup_on S Z r hMaps hSurj mu hMu factor
  change (∏ z ∈ S,
      (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * V.residue (U z j))) ^ mu z) =
    ∏ y ∈ Z, (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * y j)) ^ M y at hRegroup
  rw [hRegroup] at hTC
  refine ⟨Z, M, a, hZ, ha, hM, ?_⟩
  rw [generic_resultantCriterion_eq_formal]
  simpa only [bivariateOther] using hTC
end APSCounting893.Main
end Component_21

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    ∃ (Z : Finset (Affine K (F.n+1))) (M : Affine K (F.n+1) → ℕ) (a : K),
      (Z : Set _) = FieldGeometry.zeroFiber F D.c ∧ a ≠ 0 ∧
      (∀ y ∈ Z, 0 < M y) ∧
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
        (nestedTrailing [0,1,2] (auxiliaryResultant F.F D.c D.alpha lam d))) =
        Polynomial.C a * ∏ y ∈ Z,
          (Polynomial.X - Polynomial.C (∑ j : Fin (F.n+1), lam j * y j)) ^ M y := by
  exact actual_zero_fiber_resultant_product_proof K F D lam d hd hDegree

