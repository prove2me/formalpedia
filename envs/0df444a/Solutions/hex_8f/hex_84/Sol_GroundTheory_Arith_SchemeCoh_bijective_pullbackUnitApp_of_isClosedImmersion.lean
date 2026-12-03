-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:52.1894+00:00
-- url     : https://prove2.me/submissions/3ddfdddc-106c-48d6-85d7-fb16bcc8c685

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_10.hex_45.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackSection_of_surjective
import Theorems.hex_46.hex_8d.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_comp_left_iff
import Theorems.hex_0e.hex_36.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_comp_right_iff
import Theorems.hex_cb.hex_3a.Thm_GroundTheory_Arith_SchemeCoh_bijective_pullbackUnitApp_congr
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (ψ : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) [IsClosedImmersion (ψ ∣_ V)]
    (hkill : ∀ a : Γ(X, V.ι ''ᵁ ⊤), ψ.app (V.ι ''ᵁ ⊤) a = 0 →
      ∀ m : Γ(F, V.ι ''ᵁ ⊤), a • m = 0) :
    Function.Bijective (Etale.pullbackUnitApp ψ F V) := by
  rw [← bijective_pullbackUnitApp_comp_left_iff (ψ ⁻¹ᵁ V).ι ψ F V (by simp),
    ← morphismRestrict_ι ψ V, bijective_pullbackUnitApp_comp_right_iff (ψ ∣_ V) V.ι F V (by simp),
    bijective_pullbackUnitApp_congr _ _ (Scheme.Opens.ι_preimage_self V)]
  have : IsAffine V := hV
  obtain ⟨hT, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (ψ ∣_ V)
  let e := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app F
  have : ((Scheme.Modules.pullback V.ι).obj F).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso e inferInstance
  refine bijective_pullbackSection_of_surjective (ψ ∣_ V) _ hsurj fun a ha n => ?_

  have ha' : ψ.app (V.ι ''ᵁ ⊤) a = 0 := by
    rw [morphismRestrict_appTop] at ha
    have hinj := (ConcreteCategory.bijective_of_isIso
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage ψ V ⊤)).op)).1
    exact hinj (by rw [map_zero]; exact ha)
  have key : ∀ n' : Γ(F.restrict V.ι, ⊤), a • n' = 0 := fun n' => by
    have hi := ConcreteCategory.bijective_of_isIso (F.restrictAppIso V.ι ⊤).hom
    apply hi.1
    have hs := congrArg (fun φ : Γ(F.restrict V.ι, ⊤) ⟶ Γ(F, V.ι ''ᵁ ⊤) => φ n')
      (Scheme.Modules.smul_restrictAppIso_hom V.ι F ⊤ a)
    simp only [ConcreteCategory.comp_apply, Scheme.Opens.ι_appIso, Iso.refl_inv] at hs
    change (F.restrictAppIso V.ι ⊤).hom (a • n') = _
    rw [map_zero]
    refine (show _ = _ from hs).trans ?_
    exact hkill a ha' _
  have h1 : n = e.hom.app ⊤ (e.inv.app ⊤ n) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id]
    rfl
  rw [h1, ← Scheme.Modules.Hom.app_smul, key, map_zero]
end GroundTheory.Arith.SchemeCoh
