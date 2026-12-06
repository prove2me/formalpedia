-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Extend.extMap_app_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:11.389477+00:00
-- url     : https://prove2.me/submissions/0b72e21a-4086-48f0-9db1-8cd9989eb682

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_CompanionTheory_GE_Extend_extMap_app
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_CompanionTheory_GE_Extend_map_injective_of_le_of_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
variable {X : Scheme.{0}} (O : X.Opens) {P : X.Modules} {E : (O : Scheme.{0}).Modules}
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution (f : P.restrict O.ι ⟶ E) (S : Subobject E) (W : (O : Scheme.{0}).Opens)
    (x : Γ(P, O.ι ''ᵁ W)) :
    (extMap O f S).app (O.ι ''ᵁ W) x = 0 ↔
      (cokernel.π S.arrow).app W (f.app W ((P.restrictAppIso O.ι W).inv x)) = 0 := by
  have h1 : W ≤ O.ι ⁻¹ᵁ (O.ι ''ᵁ W) := (O.ι.preimage_image_eq W).ge
  have h2 : O.ι ⁻¹ᵁ (O.ι ''ᵁ W) ≤ W := (O.ι.preimage_image_eq W).le
  set y := (P.restrictAppIso O.ι _).inv
    (P.presheaf.map (homOfLE (O.ι.image_preimage_le (O.ι ''ᵁ W))).op x) with hy
  have hres : (P.restrict O.ι).presheaf.map (homOfLE h1).op y = (P.restrictAppIso O.ι W).inv x := by
    rw [hy, Scheme.Modules.restrictAppIso_inv_map_apply]
    change P.presheaf.map _ (P.presheaf.map _ x) = x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hid : ∀ g : Opposite.op (O.ι ''ᵁ W) ⟶ Opposite.op (O.ι ''ᵁ W), P.presheaf.map g x = x := by
      intro g
      rw [show g = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
      rfl
    exact hid _
  have key : (cokernel S.arrow).presheaf.map (homOfLE h1).op
      ((f ≫ cokernel.π S.arrow).app (O.ι ⁻¹ᵁ (O.ι ''ᵁ W)) y) =
      (cokernel.π S.arrow).app W (f.app W ((P.restrictAppIso O.ι W).inv x)) := by
    have nat := ConcreteCategory.congr_hom
      ((f ≫ cokernel.π S.arrow).mapPresheaf.naturality (homOfLE h1).op) y
    refine nat.symm.trans ?_
    change (f ≫ cokernel.π S.arrow).app W ((P.restrict O.ι).presheaf.map (homOfLE h1).op y) = _
    rw [hres, Scheme.Modules.Hom.comp_app]
    rfl
  rw [extMap_app, ← key]
  constructor
  · intro h
    rw [h]
    exact AddMonoidHom.map_zero _
  · intro h
    exact map_injective_of_le_of_le _ h1 h2 (h.trans (map_zero _).symm)
end GlobalTheory.CompanionTheory.GE.Extend
