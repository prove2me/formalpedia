-- Prove2me | solution 1 for GlobalTheory.CM.lie_tensor_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:55:08.401379+00:00
-- url     : https://prove2.me/submissions/78b88a1e-3655-4a64-8372-cd67d970ed37

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieTensorLine
import Theorems.hex_79.hex_12.Thm_GlobalTheory_GrpTangent_epsScale_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_Serre_Lie_hom_smul_left
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CM
private theorem isLieComb_one_iff {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (r : R)
    (v w : epsR R ⟶ G) : IsLieComb ![r] ![v] w ↔ w.left = spMap (epsScaleR r) ≫ v.left := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu 0
  · intro h
    exact ⟨![w], fun i ↦ by rw [Subsingleton.elim i 0]; exact h, by simp⟩
end GlobalTheory.CM
end

set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
theorem _root_.solution :
    ∀ (R O : Type) [CommRing R] [CommRing O] [Algebra O R] (G A : Over (Sp R)) [GrpObj G]
      [IsCommMonObj G] [GrpObj A] [IsCommMonObj A] (a : OAct O G) (b : OAct O A) (M : Type)
      [AddCommGroup M] [Module O M] (t : Serre.IsTensor A b G a M) (v : epsR R ⟶ G),
      Module.Finite O M → Module.Projective O M → IsLieBasis ![v] →
      (∀ c, IsLieComb ![algebraMap O R c] ![v] (v ≫ a.act c)) →
      ∃ e : TensorProduct O R M → (epsR R ⟶ A), Function.Injective e ∧
        (∀ u, IsTangent u ↔ u ∈ Set.range e) ∧ (∀ z z', e (z + z') = e z * e z') ∧
        (∀ (r : R) z, IsLieComb ![r] ![e z] (e (r • z))) ∧
        ∀ m, e (TensorProduct.tmul O 1 m) = v ≫ t.tmul m := by
  intro R O _ _ _ G A _ _ _ _ a b M _ _ t v _ _ hv hc
  have hτ := fun c ↦ (isLieComb_one_iff _ _ _).mp (hc c)
  let e := t.lieEquivLine b hv hτ
  refine ⟨fun z ↦ (e z).hom, fun z z' h ↦ e.injective (Serre.Lie.ext h), fun u ↦ ⟨fun hu ↦ ?_, ?_⟩,
    fun z z' ↦ by simp only [map_add, Serre.Lie.hom_add], fun r z ↦ ?_, fun m ↦ ?_⟩
  · exact ⟨e.symm (Serre.Lie.mk b u hu), by simp⟩
  · rintro ⟨z, rfl⟩
    exact (e z).isTangent
  · beta_reduce
    rw [isLieComb_one_iff, map_smul]
    exact Serre.Lie.hom_smul_left r (e z)
  · change (t.lieEquivLine b hv hτ _).hom = _
    rw [Serre.IsTensor.hom_lieEquivLine_tmul, GrpTangent.epsScale_one, Category.id_comp]
end GlobalTheory.CM
