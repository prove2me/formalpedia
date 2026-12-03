-- Prove2me | solution 1 for GroundTheory.Global.exists_comp_frobeniusIsogeny_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:12:59.142794+00:00
-- url     : https://prove2.me/submissions/7dc93322-3ac6-4b26-9fd7-b3bf901d8234

import Mathlib
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Theorems.hex_62.hex_1a.Thm_GroundTheory_Global_exists_frobeniusPoint_eq
import Theorems.hex_1c.hex_d2.Thm_GroundTheory_Global_fieldRange_le_powField_of_not_isSeparable
import Theorems.hex_3f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genX
import Theorems.hex_54.hex_06.Thm_GroundTheory_Arith_Abelian_Isogeny_comap_genY
import Theorems.hex_7e.hex_f5.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_val
import Theorems.hex_be.hex_80.Thm_GroundTheory_Arith_Abelian_Isogeny_genEval_app
import Theorems.hex_44.hex_ff.Thm_GroundTheory_Arith_Abelian_Isogeny_val_eq_some_x_y
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e7.hex_d5.Thm_GroundTheory_Global_fieldRange_comap_frobeniusIsogeny
import Theorems.hex_19.hex_b3.Thm_GroundTheory_Global_frobeniusIsogeny_app
import Theorems.hex_41.hex_fc.Thm_P2M_GroundTheory_Arith_Abelian_Isogeny_ext__e5b6feb17f3e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] (p : ℕ)
  [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') (hφ : ¬ φ.IsSeparable) :
    ∃ ψ : Isogeny (frobeniusTwist E p) E', ψ.comp (frobeniusIsogeny E p) = φ := by
  classical
  have hle := fieldRange_le_powField_of_not_isSeparable p φ hφ
  rw [← fieldRange_comap_frobeniusIsogeny E p] at hle
  obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle (AlgHom.mem_fieldRange.mpr ⟨genX E', φ.comap_genX⟩))
  obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.mp (hle (AlgHom.mem_fieldRange.mpr ⟨genY E', φ.comap_genY⟩))
  have hns : (E'.baseChange (frobeniusTwist E p).toAffine.FunctionField).toAffine.Nonsingular a b :=
    (E'.toAffine.baseChange_nonsingular (frobeniusIsogeny E p).comap.toRingHom.injective a b).mp (by
      rw [ha, hb]
      exact φ.nonsingular)
  have ht : Transcendental F a := fun h => φ.transcendental_alt (by rw [← ha]; exact h.algHom (frobeniusIsogeny E p).comap)
  set Q : (E'.baseChange (frobeniusTwist E p).toAffine.FunctionField).toAffine.Point :=
    .some a b hns with hQdef
  have hQ : Point.map (frobeniusIsogeny E p).comap Q = φ.1 := by
    rw [φ.val_eq_some_x_y, hQdef, Point.map_some]
    simp only [Point.some.injEq]
    exact ⟨ha, hb⟩

  have key : ∀ {L : Type u} [Field L] [Algebra F L] [CharP L p] [DecidableEq L]
      (R : (E.baseChange L).toAffine.Point) (hR : IsGenPt E R)
      (h' : IsGenPt (frobeniusTwist E p) (frobeniusPoint E p L R)),
      Point.map (genEval _ (frobeniusPoint E p L R) h') Q = φ.app R hR := by
    intro L _ _ _ _ R hR h'
    rw [genEval_congr _ (frobeniusIsogeny_app E p R hR).symm h'
      ((frobeniusIsogeny E p).isGenPt_app R hR), Isogeny.genEval_app, ← Point.map_map, hQ]
    rfl
  have hresp : RespectsAdd (frobeniusTwist E p) E' Q := by
    rw [respectsAdd_iff]
    intro L _ _ _ P₁ P₂ h₁ h₂ h₃
    have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
    have : CharP (AlgebraicClosure L) p :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure L)).injective p
    let σ : L →ₐ[F] AlgebraicClosure L := IsScalarTower.toAlgHom F L (AlgebraicClosure L)
    obtain ⟨R₁, e₁⟩ := exists_frobeniusPoint_eq (E := E) p (Point.map σ P₁)
    obtain ⟨R₂, e₂⟩ := exists_frobeniusPoint_eq (E := E) p (Point.map σ P₂)
    have e₃ : frobeniusPoint E p _ (R₁ + R₂) = Point.map σ (P₁ + P₂) := by
      rw [frobeniusPoint_add, e₁, e₂, map_add]
    have gen : ∀ {R P} (hP : IsGenPt (frobeniusTwist E p) P)
        (e : frobeniusPoint E p (AlgebraicClosure L) R = Point.map σ P), IsGenPt E R :=
      fun hP e => (isGenPt_frobeniusPoint_iff E p _).mp (e ▸ isGenPt_map _ σ hP)
    have step : ∀ (P : ((frobeniusTwist E p).baseChange L).toAffine.Point)
        (hP : IsGenPt (frobeniusTwist E p) P) (R : (E.baseChange (AlgebraicClosure L)).toAffine.Point)
        (e : frobeniusPoint E p _ R = Point.map σ P),
        Point.map σ (Point.map (genEval _ P hP) Q) = φ.app R (gen hP e) := by
      intro P hP R e
      rw [Point.map_map, ← genEval_map, genEval_congr _ e.symm _
        ((isGenPt_frobeniusPoint_iff E p R).mpr (gen hP e))]
      exact key R _ _
    apply Point.map_injective (W' := E') σ
    rw [map_add, step _ h₁ R₁ e₁, step _ h₂ R₂ e₂, step _ h₃ _ e₃]
    exact φ.app_add (gen h₁ e₁) (gen h₂ e₂) (gen h₃ e₃)
  refine ⟨⟨Q, (isIsogeny_iff _).mpr ⟨ht, hresp⟩⟩, Isogeny.ext' ?_⟩
  exact (Isogeny.comp_val _ _).trans hQ
end GroundTheory.Global
