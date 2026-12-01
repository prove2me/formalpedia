-- Prove2me | solution 1 for APSCounting893.Main.field_generic_line_system_finite_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:56:23.028242+00:00
-- url     : https://prove2.me/submissions/702e6eb0-a87f-4410-98e2-cbad5dd97fb9

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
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

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F) :
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Finite ∧
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Nonempty := by
  exact FieldGeometry.field_generic_line_system_finite_nonempty_proof K V F D
