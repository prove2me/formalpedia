-- Prove2me | solution 1 for GlobalTheory.GrpAlg.exists_operation_of_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:06:42.672714+00:00
-- url     : https://prove2.me/submissions/22bd1c99-6710-4ac4-95d5-4a65fefe6004

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAlgebraizationGroupOperationsCdvr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GrpAlg
namespace GlobalTheory.GrpAlg
theorem _root_.solution {S : Scheme.{0}} {R : ℕ → Scheme.{0}} (s : ∀ e, R e ⟶ S)
    (r : ∀ e, R e ⟶ R (e + 1)) (Y : ∀ e, Over (R e)) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
    (hβ : ∀ e, β e ≫ (Y (e + 1)).hom = (Y e).hom ≫ r e)
    (B : Over S) (b : ∀ e, (Y e).left ⟶ B.left) (hb : ∀ e, IsPullback (b e) (Y e).hom B.hom (s e))
    (hβb : ∀ e, β e ≫ b (e + 1) = b e)
    (W : Over S) (Z : ∀ e, Over (R e)) (w : ∀ e, (Z e).left ⟶ W.left)
    (hw : ∀ e, IsPullback (w e) (Z e).hom W.hom (s e)) (ζ : ∀ e, (Z e).left ⟶ (Z (e + 1)).left)
    (hζ : ∀ e, ζ e ≫ (Z (e + 1)).hom = (Z e).hom ≫ r e) (hζw : ∀ e, ζ e ≫ w (e + 1) = w e)
    (ext : ∀ f : ∀ e, (Z e).left ⟶ B.left, (∀ e, f e ≫ B.hom = w e ≫ W.hom) →
      (∀ e, ζ e ≫ f (e + 1) = f e) → ∃ g : W ⟶ B, ∀ e, w e ≫ g.left = f e)
    (J : Type) (p : J → (W ⟶ B)) (op : ∀ e (T : Over (R e)), (J → (T ⟶ Y e)) → (T ⟶ Y e))
    (nat : ∀ e T T' (t : T' ⟶ T) (x : J → (T ⟶ Y e)), t ≫ op e T x = op e T' fun i => t ≫ x i)
    (cmp : ∀ e (T : Over (R e)) (x : J → (T ⟶ Y e)) (x₀ : J → (Over.mk (T.hom ≫ r e) ⟶ Y (e + 1))),
      (∀ i, (x₀ i).left = (x i).left ≫ β e) → (op (e + 1) _ x₀).left = (op e T x).left ≫ β e) :
    ∃ g : W ⟶ B, ∀ e (T : Over (R e)) (x : J → (T ⟶ Y e)) (t : Over.mk (T.hom ≫ s e) ⟶ W),
      (∀ i, (t ≫ p i).left = (x i).left ≫ b e) → (t ≫ g).left = (op e T x).left ≫ b e := by
  have hp : ∀ e i, (w e ≫ (p i).left) ≫ B.hom = (Z e).hom ≫ s e :=
    fun e i => by rw [Category.assoc, Over.w (p i), (hw e).w]
  obtain ⟨X, hX⟩ : ∃ X : ∀ e, J → (Z e ⟶ Y e), ∀ e i, (X e i).left ≫ b e = w e ≫ (p i).left :=
    ⟨fun e i => Over.homMk ((hb e).lift _ _ (hp e i)) ((hb e).lift_snd _ _ _),
      fun e i => (hb e).lift_fst _ _ (hp e i)⟩
  obtain ⟨g, hg⟩ := ext (fun e => (op e _ (X e)).left ≫ b e)
    (fun e => by rw [Category.assoc, (hb e).w, ← Category.assoc, Over.w (op e _ (X e)), (hw e).w])
    (fun e => by
      obtain ⟨tr, h₁⟩ : ∃ tr : Over.mk ((Z e).hom ≫ r e) ⟶ Z (e + 1), tr.left = ζ e :=
        ⟨Over.homMk (ζ e) (hζ e), rfl⟩
      have h₂ := cmp e _ (X e) (fun i => tr ≫ X (e + 1) i) fun i => by
        apply (hb (e + 1)).hom_ext
        · rw [Over.comp_left, Category.assoc, Category.assoc, hX, hβb, hX, ← Category.assoc, h₁]
          exact congrArg (· ≫ (p i).left) (hζw e)
        · rw [Over.w, Category.assoc, hβ, ← Category.assoc, Over.w (X e i)]
          rfl
      rw [← nat, Over.comp_left, h₁] at h₂
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b (e + 1)) h₂).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hβb e)))))
  refine ⟨g, fun e T x t ht => ?_⟩
  obtain ⟨t', h₁⟩ : ∃ t' : T ⟶ Z e, t'.left ≫ w e = t.left :=
    ⟨Over.homMk ((hw e).lift t.left T.hom (Over.w t)) ((hw e).lift_snd _ _ _),
      (hw e).lift_fst _ _ (Over.w t)⟩
  have h₂ : x = fun i => t' ≫ X e i := funext fun i => Over.OverMorphism.ext <| by
    apply (hb e).hom_ext
    · rw [← ht, Over.comp_left, Over.comp_left, Category.assoc, hX, ← Category.assoc, h₁]
    · rw [Over.w, Over.w]
  rw [h₂, ← nat, Over.comp_left, Over.comp_left, Category.assoc, ← hg e, ← Category.assoc, h₁]
end GlobalTheory.GrpAlg
