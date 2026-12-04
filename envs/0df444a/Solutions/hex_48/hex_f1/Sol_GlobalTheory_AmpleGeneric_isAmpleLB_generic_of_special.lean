-- Prove2me | solution 1 for GlobalTheory.AmpleGeneric.isAmpleLB_generic_of_special
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:07:16.662395+00:00
-- url     : https://prove2.me/submissions/6c37629e-edca-4869-83a3-3daa19afe79a

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_49.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfAmpleOnClosedSubschemeLocalBase
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_0d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBGenericOfSpecial
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_AbLaw_isProper_of_isProjBy
import Theorems.hex_ed.hex_b6.Thm_GlobalTheory_AmpleLocalBase_relAmple_of_closed
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_IsAmpleLB_pull_of_isAffineHom
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_ProjSpace_isProjBy_iff_isProjOver
import Theorems.hex_1f.hex_ef.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback_spMap
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
open GlobalTheory GlobalTheory.AmpleGeneric
namespace GlobalTheory.AmpleGeneric
theorem _root_.solution : ∀ (O E κ : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E] [Field κ] [Algebra O κ], Function.Surjective (algebraMap O κ) → ∀ (W C W₀ : Scheme.{0}) (f : W ⟶ Sp O) (q : C ⟶ Sp E) (φ : C ⟶ W) (f₀ : W₀ ⟶ Sp κ) (b : W₀ ⟶ W), IsProjOver f → Flat f → IsPullback φ q f (spMap (algebraMap O E)) → IsPullback b f₀ f (spMap (algebraMap O κ)) → ∀ M : LB W, M.IsLB → IsAmpleLB (M.pull b) → IsAmpleLB (M.pull φ) := by
  intro O E κ _ _ _ _ _ _ _ hs W C W₀ f q φ f₀ b hP hF H H₀ M hM hA₀
  have hP₀ : IsProjOver f₀ := GlobalTheory.ProjSpace.isProjOver_of_isPullback_spMap _ H₀ hP
  have hB₀ : GlobalTheory.AbLaw.IsProjBy f₀ := (GlobalTheory.ProjSpace.isProjBy_iff_isProjOver f₀).2 hP₀
  have hB : GlobalTheory.AbLaw.IsProjBy f := (GlobalTheory.ProjSpace.isProjBy_iff_isProjOver f).2 hP
  have : IsProper (Over.mk f₀).hom := GlobalTheory.AbLaw.isProper_of_isProjBy κ W₀ f₀ hB₀
  have hR₀ : ReciprocityTheory.ChartRestriction.G.Out.RelAmple (Over.mk f₀) (M.pull b) :=
    (GlobalTheory.relAmple_iff_isAmpleLB_of_isAffine (Over.mk f₀) (LB.isLB_pull hM b)).2 hA₀
  have hR : ReciprocityTheory.ChartRestriction.G.Out.RelAmple (Over.mk f) M :=
    GlobalTheory.AmpleLocalBase.relAmple_of_closed O (Over.mk f) M hF hB hM κ (algebraMap O κ) hs (Over.mk f₀) b H₀
      (M.pull b) (LB.isLB_pull hM b) (GlobalTheory.lbIso_refl (LB.isLB_pull hM b)) hR₀
  have hAmp : IsAmpleLB M := GlobalTheory.isAmpleLB_of_relAmple_of_isAffine (Over.mk f) hM hR
  have : IsAffineHom φ := MorphismProperty.of_isPullback H.flip inferInstance
  exact hAmp.pull_of_isAffineHom φ
end GlobalTheory.AmpleGeneric
