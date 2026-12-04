-- Prove2me | solution 1 for GlobalTheory.UU.FormalTorusPts.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:16.483308+00:00
-- url     : https://prove2.me/submissions/24c99ead-1086-4a1e-a1be-245c6744600b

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
import Theorems.hex_42.hex_a8.Thm_GlobalTheory_UU_FormalTorusPts_scal_comp
import Theorems.hex_09.hex_60.Thm_GlobalTheory_UU_FormalTorusPts_scal_specMap
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_UU_FormalTorusPts_exists_lift_quot
import Theorems.hex_be.hex_85.Thm_GlobalTheory_UU_FormalTorusPts_lev_thick
import Theorems.hex_cb.hex_7a.Thm_GlobalTheory_UU_FormalTorusPts_pt_char
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_UU_FormalTorusPts_pt_hom
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
namespace GlobalTheory.UU.FormalTorusPts
theorem _root_.solution (e : ℕ) (a : Multiplicative X →* Wˣ) {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of W)) (τ : Z ⟶ (splitTorus _ X).left)
    (h : τ ≫ (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) X).hom ≫ thick R I e =
      r ≫ Spec.map (CommRingCat.ofHom (algebraMap R W)))
    (hχ : ∀ χ, τ.appTop.hom (charUnit _ X χ).val = scal r (a (Multiplicative.ofAdd χ)).val) :
    ∃ r', r' ≫ adicLevelι (I.map (algebraMap R W)) (e + 1) = r ∧ r' ≫ (pt I e a).left = τ := by
  have hk : ∀ w ∈ (I.map (algebraMap R W)) ^ (e + 1), scal r w = 0 := by
    have : (I.map (algebraMap R W)) ^ (e + 1) ≤ RingHom.ker
        ((Scheme.ΓSpecIso (CommRingCat.of W)).inv ≫ r.appTop).hom := by
      rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro v hv
      change scal r (algebraMap R W v) = 0
      rw [← scal_specMap, ← h, ← Category.assoc, scal_specMap, Ideal.Quotient.eq_zero_iff_mem.2 hv]
      simp [scal]
    exact fun w hw => this hw
  obtain ⟨r', hr⟩ := exists_lift_quot _ r hk
  refine ⟨r', hr, splitTorus_left_hom_ext _ _ ?_ fun χ => ?_⟩
  · rw [← cancel_mono (thick R I e), Category.assoc, Category.assoc, Category.assoc, h,
      ← Category.assoc (pt I e a).left, pt_hom, lev_thick, ← hr]
    exact (Category.assoc _ _ _).symm
  · rw [hχ, ← hr, scal_comp, ← pt_char, Scheme.Hom.comp_appTop]
    rfl
end GlobalTheory.UU.FormalTorusPts
