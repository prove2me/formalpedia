-- Prove2me | solution 1 for GroundTheory.Global.halfUniversal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:42.553249+00:00
-- url     : https://prove2.me/submissions/da5edc61-520d-4f5f-8d13-628c6e379734

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Theorems.hex_74.hex_29.Thm_GroundTheory_Global_map_genEval_map
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
universe u
variable {F : Type u} [Field F]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
  (Q : (E'.baseChange E.toAffine.FunctionField).toAffine.Point)
namespace GroundTheory.Global
theorem _root_.solution (hQ : UnivAdd Q) {L M : Type*} [Field L] [Algebra F L] [Field M]
    [Algebra F M] [Algebra L M] [IsScalarTower F L M] [DecidableEq L] [DecidableEq M]
    (A : (E.baseChange L).toAffine.Point) (hA : IsGenPt E A) (B : (E.baseChange M).toAffine.Point)
    (hB : TransOver E L B) :
    Point.map (genEval E _ (hB.add_left A).isGenPt) Q =
      Point.map (genEval E _ (isGenPt_map E (IsScalarTower.toAlgHom F L M) hA)) Q +
        Point.map (genEval E B hB.isGenPt) Q := by
  set Fv := E.toAffine.FunctionField
  set σA := genEval E A hA
  letI : Algebra Fv L := σA.toRingHom.toAlgebra
  letI : Algebra Fv M := ((algebraMap L M).comp σA.toRingHom).toAlgebra
  haveI : IsScalarTower Fv L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F Fv M := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap F M c = algebraMap L M (σA (algebraMap F Fv c))
    rw [σA.commutes, ← IsScalarTower.algebraMap_apply]
  cases B with
  | zero => exact hB.elim
  | some x y h =>
  have h' : ((E.baseChange Fv).baseChange M).toAffine.Nonsingular x y := by
    rw [baseChange_baseChange]; exact h
  have hB' : IsGenPt (E.baseChange Fv) (Point.some x y h') :=
    Transcendental.restrictScalars (R := Fv) (S := L) σA.toRingHom.injective hB
  set τ₀ := genEval (E.baseChange Fv) _ hB'
  set τ : univField E →ₐ[F] M := τ₀.restrictScalars F
  have c₂ : Point.map τ (univPt₂ E) = Point.some x y h := by
    rw [univPt₂, GroundTheory.Arith.Abelian.genericPoint, pointCongr_some, Point.map_some, Point.some.injEq]
    exact ⟨genEval_genX (E.baseChange Fv) _ hB', genEval_genY (E.baseChange Fv) _ hB'⟩
  have hcomp : τ.comp (IsScalarTower.toAlgHom F Fv (univField E)) =
      (IsScalarTower.toAlgHom F L M).comp σA := by
    exact AlgHom.ext fun f => τ₀.commutes f
  have c₁ : Point.map τ (univPt₁ E) = Point.map (IsScalarTower.toAlgHom F L M) A := by
    rw [univPt₁, Point.map_map, hcomp, ← Point.map_map, map_genEval_genericPoint]
  have e := congrArg (Point.map τ) hQ
  rw [map_add, ← map_genEval_map Q τ _ (isGenPt_map E τ (isGenPt_univPt₁₂ E)),
    ← map_genEval_map Q τ _ (isGenPt_map E τ (isGenPt_univPt₁ E)),
    ← map_genEval_map Q τ _ (isGenPt_map E τ (isGenPt_univPt₂ E))] at e
  rw [genEval_congr E (by rw [map_add, c₁, c₂]) _ (hB.add_left A).isGenPt,
    genEval_congr E c₁ _ (isGenPt_map E (IsScalarTower.toAlgHom F L M) hA),
    genEval_congr E c₂ _ hB.isGenPt] at e
  exact e
end GroundTheory.Global
