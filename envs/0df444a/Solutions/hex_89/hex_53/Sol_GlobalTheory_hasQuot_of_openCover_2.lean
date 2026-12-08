-- Prove2me | solution 2 for GlobalTheory.hasQuot_of_openCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:34:33.287412+00:00
-- url     : https://prove2.me/submissions/1aa3d6c8-55e1-458e-9feb-f72a9e6380b2

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_88.hex_9e.Thm_GlobalTheory_QuotGlue_cover_ext
import Theorems.hex_34.hex_dd.Thm_GlobalTheory_QuotGlue_cover_glue
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_QuotGlue_cover_pull
import Theorems.hex_6b.hex_31.Thm_GlobalTheory_QuotGlue_kerSet
import Theorems.hex_f1.hex_ee.Thm_GlobalTheory_QuotGlue_isIsog_of_cover
import Theorems.hex_5a.hex_dc.Thm_GlobalTheory_QuotGlue_exists_pull
import Theorems.hex_6a.hex_df.Thm_GlobalTheory_QuotGlue_exists_cancel
import Theorems.hex_1d.hex_80.Thm_GlobalTheory_QuotGlue_overlap
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_85.hex_c0.Thm_GlobalTheory_IsogDescent_kerSet
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory.QuotGlue
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (𝔓 : Ideal (𝓞 E)) (p i : ℕ) (S : Scheme.{0}) [IsReduced S] (s : S ⟶ Sp (KA l)) (o : Ob D l s) (K : Set o.t.G.left), admitted l 𝔓 p → HeckeSet D o.t 𝔓 p i K → (∀ q : S, ∃ (U : S.Opens) (o' : Ob D l (U.ι ≫ s)) (m : ObjMap o' o U.ι), q ∈ U ∧ HasQuot o' p (m.toSABMap.φ ⁻¹' K)) → HasQuot o p K := by
  intro E _ _ _ H D l Xo 𝔓 p i S _ s o K hA hH h
  choose U o' m hU a ψ hI hK using h
  have hrep : ∀ q, ∃ c : (U q).toScheme ⟶ Xo.X, c ≫ Xo.s = (U q).ι ≫ s ∧ Nonempty (ObjMap (a q) Xo.univ c) :=
    fun q => (Xo.rep _ _ (isReduced_of_isOpenImmersion (U q).ι) (a q)).exists
  choose c hc hn using hrep
  have n := fun q => (hn q).some
  have cov : ∀ x : S, ∃ (q : S) (y : (U q).toScheme), (U q).ι y = x := fun x => ⟨x, ⟨x, hU x⟩, rfl⟩
  have io : ∀ q, IsOpenImmersion (m q).cm.F := fun q =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (m q).cart.1.flip inferInstance
  have covG := cover_pull cov fun q => (m q).cart.1
  have ov := fun q q' => overlap Xo hA hH (m q) (m q') (hI q) (hI q') (hK q) (hK q') (hc q) (hc q') (n q) (n q')
  obtain ⟨F, hF⟩ := cover_glue (fun q => (U q).ι) cov c fun q q' => (ov q q').1
  obtain ⟨Φ, hΦ⟩ := cover_glue (fun q => (m q).cm.F) covG (fun q => (ψ q).left ≫ (n q).cm.F) fun q q' => (ov q q').2
  have hFs : F ≫ Xo.s = s := cover_ext _ cov fun q => by rw [← Category.assoc, hF, hc]
  obtain ⟨o₂, ⟨n₂⟩⟩ := exists_pull F hFs Xo.univ
  have hw : Φ ≫ Xo.univ.t.G.hom = o.t.G.hom ≫ F := cover_ext _ covG fun q => by
    rw [← Category.assoc, hΦ, Category.assoc, (n q).cart.1.w, ← Category.assoc, Over.w, ← Category.assoc,
      (m q).cart.1.w, Category.assoc, hF]
  let χ : o.t.G ⟶ o₂.t.G := Over.homMk (n₂.cart.1.lift Φ o.t.G.hom hw) (n₂.cart.1.lift_snd _ _ _)
  have hχ : χ.left ≫ n₂.cm.F = Φ := n₂.cart.1.lift_fst _ _ _
  choose b hb using fun q => exists_cancel (hF q) n₂ (n q)
  have hψ : ∀ q, (ψ q).left ≫ (b q).cm.F = (m q).cm.F ≫ χ.left := fun q => by
    refine n₂.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hχ, hΦ, hb]
    · rw [Category.assoc, Category.assoc, Over.w, (b q).cart.1.w, (m q).cart.1.w, ← Category.assoc, Over.w]
  exact ⟨o₂, χ, isIsog_of_cover cov m b χ ψ hψ hI, kerSet cov (fun q => (m q).cart.1) (fun q => (b q).cart.1)
    (fun q => (b q).cm.e_comm.trans (by rw [(b q).base]; rfl)) χ ψ hψ K hK⟩
end GlobalTheory
