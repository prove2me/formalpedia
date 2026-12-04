-- Prove2me | solution 1 for GlobalTheory.UU.FormalTorusPts.isAdicFamily_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:48.66662+00:00
-- url     : https://prove2.me/submissions/c8eff202-53f1-4709-bbc9-ee62b48aad9e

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
import Theorems.hex_be.hex_85.Thm_GlobalTheory_UU_FormalTorusPts_lev_thick
import Theorems.hex_cb.hex_7a.Thm_GlobalTheory_UU_FormalTorusPts_pt_char
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_UU_FormalTorusPts_pt_hom
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_36.hex_92.Thm_P2M_GlobalTheory_adicLevelMap___951f147d84c7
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
theorem _root_.solution
    (hi : ∀ e, TorusCompat (thickTrans R I e) (thickMap R I e G) (i e) (i (e + 1)))
    (a : Multiplicative X →* Wˣ) : IsAdicFamily (I.map (algebraMap R W)) (gpt I i a) := by
  intro e
  obtain ⟨τ, h1, h2, h3⟩ := hi e
  have h4 : adicLevelMap (I.map (algebraMap R W)) (Nat.le_succ (e + 1)) ≫ (pt I (e + 1) a).left =
      (pt I e a).left ≫ τ := by
    refine splitTorus_left_hom_ext _ _ ?_ fun χ => ?_
    · rw [← cancel_mono (thick R I (e + 1))]
      simp only [Category.assoc]
      rw [← Category.assoc (pt I (e + 1) a).left, pt_hom, lev_thick, (reassoc_of% _root_.P2M_GlobalTheory_adicLevelMap___951f147d84c7),
        ← Category.assoc τ, h1, Category.assoc, thickTrans_comp, ← Category.assoc, pt_hom, lev_thick]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp,
        RingHom.comp_apply, RingHom.comp_apply, h2, pt_char, pt_char, ← scal_comp, adicLevelMap_ι]
  have h5 : thickMap R I e G ≫ pullback.fst G.hom (thick R I (e + 1)) =
      pullback.fst G.hom (thick R I e) := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  rw [gpt, gpt, ← Category.assoc, h4, Category.assoc, ← Category.assoc τ, h3, Category.assoc, h5]
end GlobalTheory.UU.FormalTorusPts
