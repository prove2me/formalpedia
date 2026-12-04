-- Prove2me | solution 1 for GlobalTheory.UU.FormalTorusPts.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:40:04.565102+00:00
-- url     : https://prove2.me/submissions/2fcc0faa-b781-40b2-a1ca-9c7456dc6379

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
import Theorems.hex_09.hex_60.Thm_GlobalTheory_UU_FormalTorusPts_scal_specMap
import Theorems.hex_be.hex_85.Thm_GlobalTheory_UU_FormalTorusPts_lev_thick
import Theorems.hex_97.hex_6e.Thm_GlobalTheory_UU_FormalTorusPts_pt_mul
import Theorems.hex_cb.hex_7a.Thm_GlobalTheory_UU_FormalTorusPts_pt_char
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_UU_FormalTorusPts_pt_hom
import Theorems.hex_b2.hex_f0.Thm_GlobalTheory_UU_FormalTorusPts_exists_factor
import Theorems.hex_83.hex_81.Thm_GlobalTheory_UU_FormalTorusPts_gpt_hom
import Theorems.hex_71.hex_ac.Thm_GlobalTheory_UU_FormalTorusPts_isAdicFamily_aux
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.FormalTorusPts
variable {R : Type} [CommRing R] (I : Ideal R) (W : Type) [CommRing W] [Algebra R W]
variable {X : Type} [AddCommGroup X] {W}
variable {G : Over (Spec (CommRingCat.of R))}
  (i : ∀ e, splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) X ⟶ thickObj R I e G)
namespace GlobalTheory.UU.FormalTorusPts
theorem _root_.solution [GrpObj G] [IsLocalRing W] [IsAdicComplete (I.map (algebraMap R W)) W]
    (hi : ∀ e, TorusCompat (thickTrans R I e) (thickMap R I e G) (i e) (i (e + 1)))
    (hm : ∀ e, IsMonHom (i e)) (hmono : ∀ e, Mono (i e)) :
    ∃ ι' : (Multiplicative X →* Wˣ) →* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R W))) ⟶ G),
      Function.Injective ι' ∧ ∀ (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R W))) ⟶ G)
        (a : Multiplicative X →* Wˣ), x = ι' a ↔
        ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of W)) (τ : Z ⟶ (splitTorus _ X).left),
          τ ≫ (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) X).hom ≫ thick R I e =
            r ≫ Spec.map (CommRingCat.ofHom (algebraMap R W)) →
          (∀ χ, τ.appTop.hom (charUnit _ X χ).val = scal r (a (Multiplicative.ofAdd χ)).val) →
          τ ≫ (i e).left ≫ pullback.fst G.hom (thick R I e) = r ≫ x.left := by
  have ex := fun a : Multiplicative X →* Wˣ =>
    (existsUnique_over_of_isAdicFamily _ G.hom (isAdicFamily_aux I i hi a) (gpt_hom I i a)).exists
  choose g hg hg' using ex
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R W)))
  let f : (Multiplicative X →* Wˣ) → (T ⟶ G) := fun a => Over.homMk (g a) (hg a)
  have hf : ∀ a e, adicLevelι (I.map (algebraMap R W)) (e + 1) ≫ (f a).left = gpt I i a e := hg'
  have hext : ∀ (x : T ⟶ G) a,
      (∀ e, adicLevelι (I.map (algebraMap R W)) (e + 1) ≫ x.left = gpt I i a e) → x = f a :=
    fun x a h => Over.OverMorphism.ext
      (hom_ext_of_isHausdorff (I.map (algebraMap R W)) fun e => (h e).trans (hf a e).symm)
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    refine (hext _ _ fun e => ?_).symm
    have := hm e
    let k : Over.mk ((Over.mk (lev I W e)).hom ≫ thick R I e) ⟶ T :=
      Over.homMk (adicLevelι (I.map (algebraMap R W)) (e + 1)) (lev_thick I W e).symm
    have hk : ∀ c, (k ≫ f c).left = (pt I e c ≫ i e).left ≫ pullback.fst G.hom (thick R I e) :=
      fun c => (hf c e).trans (Category.assoc _ _ _).symm
    have h := SplitTorus.mul_left_comp_fst G (thick R I e) (pt I e a ≫ i e) (pt I e b ≫ i e)
      (k ≫ f a) (k ≫ f b) (hk a) (hk b)
    rw [← MonObj.comp_mul, ← MonObj.mul_comp, ← pt_mul] at h
    exact h.trans (Category.assoc _ _ _)
  refine ⟨MonoidHom.mk' f hmul, fun a b hab => ?_, fun x a => ⟨?_, fun h => hext x a fun e => ?_⟩⟩
  · refine MonoidHom.ext fun χ => Units.ext ?_
    refine IsHausdorff.StrictMono.funext' (I.map (algebraMap R W)) (a := fun n => n + 1)
      (strictMono_id.add_const 1) (f := fun _ : Unit => (a χ).val) (g := fun _ => (b χ).val)
      (fun e _ => ?_) |> (congrFun · ())
    have := hmono e
    have : Mono (i e).left := inferInstanceAs (Mono ((Over.forget _).map (i e)))
    have h1 : gpt I i a e = gpt I i b e := by
      rw [← hf, ← hf]; exact congrArg (fun y : T ⟶ G => _ ≫ y.left) hab
    rw [gpt, gpt, cancel_mono] at h1
    have h2 := pt_char I e a χ.toAdd
    rw [h1, pt_char, ← Category.id_comp (adicLevelι _ _), scal_specMap, scal_specMap] at h2
    simp only [scal, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at h2
    exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1 h2).symm
  · rintro rfl e Z r τ h hχ
    obtain ⟨r', rfl, rfl⟩ := exists_factor I e a r τ h hχ
    rw [Category.assoc, Category.assoc]
    exact congrArg (r' ≫ ·) (hf a e).symm
  · refine (h e _ _ (pt I e a).left ?_ (pt_char I e a)).symm
    rw [← Category.assoc, pt_hom, lev_thick]
end GlobalTheory.UU.FormalTorusPts
