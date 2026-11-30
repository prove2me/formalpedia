-- Prove2me | solution 1 for GlobalTheory.Et.Small.nonempty_ext_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:13.691608+00:00
-- url     : https://prove2.me/submissions/2b2a445c-39ba-4db1-bf16-86ca7f0ccc05

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_ec.hex_91.Thm_GlobalTheory_Et_Small_ext_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
namespace GlobalTheory.Et.Small
theorem _root_.solution {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w'} B]
    (Φ : A ⥤ B) (h : Good Φ) {Z : A} {Z' : B} (e : ∀ F : A, (Z ⟶ F) ≃ (Z' ⟶ Φ.obj F))
    (he : ∀ {F G : A} (g : Z ⟶ F) (f : F ⟶ G), e G (g ≫ f) = e F g ≫ Φ.map f)
    (n : ℕ) (F : A) (F' : B) (i : Φ.obj F ≅ F') : Nonempty (Ext.{w} Z F n ≃+ Ext.{w'} Z' F' n) := by
  obtain ⟨_, _, _⟩ := h
  have : Φ.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts Φ
    exact Functor.additive_of_preservesBinaryBiproducts _
  have hb := ext_bijective.{w, w'} Φ (e Z (𝟙 Z)) (fun F => by
    convert (e F).bijective using 1
    ext g
    rw [← he, Category.id_comp]) n F
  exact ⟨(AddEquiv.ofBijective _ hb).trans
    (((extFunctor.{w'} n).obj (op Z')).mapIso i).addCommGroupIsoToAddEquiv⟩
end GlobalTheory.Et.Small
