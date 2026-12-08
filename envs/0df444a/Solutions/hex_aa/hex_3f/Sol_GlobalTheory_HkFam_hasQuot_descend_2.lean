-- Prove2me | solution 2 for GlobalTheory.HkFam.hasQuot_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:38:10.217407+00:00
-- url     : https://prove2.me/submissions/038b2469-3a31-4c83-ae4b-a0984dbba54f

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_d2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineHomOfIsAffineHomPullbackSndOfFpqc
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_de.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientDescendsEtaleSurjectiveCover
import Theorems.hex_49.hex_22.Thm_GlobalTheory_HkFam_desc_pull
import Theorems.hex_57.hex_48.Thm_GlobalTheory_HkFam_desc_cancel
import Theorems.hex_32.hex_34.Thm_GlobalTheory_HkFam_desc_cocycle
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9a.hex_96.Thm_GlobalTheory_isAffineHom_of_isAffineHom_pullback_snd_of_fpqc
import Theorems.hex_7b.hex_00.Thm_GlobalTheory_isIsog_of_surjective_baseChange
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.HkFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory.HkFam
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (𝔓 : Ideal (𝓞 E)) (p i : ℕ) (S S' : Scheme.{0}) [IsReduced S] (s : S ⟶ Sp (KA l)) (π : S' ⟶ S) (o : Ob D l s) (o' : Ob D l (π ≫ s)) (m : ObjMap o' o π) (K : Set o.t.G.left), admitted l 𝔓 p → HeckeSet D o.t 𝔓 p i K → Etale π → Surjective π → QuasiCompact π → HasQuot o' p (m.toSABMap.φ ⁻¹' K) → HasQuot o p K := by
  intro E _ _ _ H D l Xo 𝔓 p i S S' _ s π o o' m K hA hK hE hS hQ ⟨o₂', ψ', hψ, hker⟩
  haveI : IsReduced S' := GlobalTheory.isReduced_of_smooth_of_isReduced π
  obtain ⟨f', ⟨hf', ⟨n'⟩⟩, -⟩ := Xo.rep S' (π ≫ s) inferInstance o₂'
  obtain ⟨c₁, c₂⟩ := desc_cocycle Xo 𝔓 p i π o o' o₂' m K hA hK ψ' hψ hker f' hf' n'
  have pm : IsPullback m.toSABMap.φ o'.t.G.hom o.t.G.hom π := m.cart.1
  have pn' : IsPullback n'.toSABMap.φ o₂'.t.G.hom Xo.univ.t.G.hom f' := n'.cart.1
  haveI : Flat m.toSABMap.φ := MorphismProperty.of_isPullback pm.flip (inferInstance : Flat π)
  haveI : Surjective m.toSABMap.φ := MorphismProperty.of_isPullback pm.flip hS
  haveI : QuasiCompact m.toSABMap.φ := MorphismProperty.of_isPullback pm.flip hQ
  haveI : EffectiveEpi π := inferInstance
  haveI : EffectiveEpi m.toSABMap.φ := inferInstance
  obtain ⟨f, hf⟩ : ∃ f : S ⟶ Xo.X, π ≫ f = f' := ⟨_, EffectiveEpi.fac π f' c₁⟩
  obtain ⟨h, hh⟩ : ∃ h, m.toSABMap.φ ≫ h = ψ'.left ≫ n'.toSABMap.φ := ⟨_, EffectiveEpi.fac _ _ c₂⟩
  have hfs : f ≫ Xo.s = s := by rw [← cancel_epi π, reassoc_of% hf, hf']
  obtain ⟨o₂, ⟨n⟩⟩ := desc_pull s f hfs Xo.univ
  obtain ⟨n₂, hn₂⟩ := desc_cancel n n' hf
  have pn : IsPullback n.toSABMap.φ o₂.t.G.hom Xo.univ.t.G.hom f := n.cart.1
  have pn₂ : IsPullback n₂.toSABMap.φ o₂'.t.G.hom o₂.t.G.hom π := n₂.cart.1
  have hw : h ≫ Xo.univ.t.G.hom = o.t.G.hom ≫ f := by
    rw [← cancel_epi m.toSABMap.φ, reassoc_of% hh, pn'.w, pm.w_assoc, hf, Over.w_assoc]
  let ψ : o.t.G ⟶ o₂.t.G := Over.homMk (pn.lift h _ hw) (pn.lift_snd _ _ _)
  have hψn : ψ.left ≫ n.toSABMap.φ = h := pn.lift_fst _ _ _
  have sq : ψ'.left ≫ n₂.toSABMap.φ = m.toSABMap.φ ≫ ψ.left := by
    apply pn.hom_ext
    · rw [Category.assoc, Category.assoc, ← hn₂, hψn, hh]
    · rw [Category.assoc, Category.assoc, pn₂.w, Over.w_assoc, Over.w, pm.w]
  have P : IsPullback m.toSABMap.φ ψ'.left ψ.left n₂.toSABMap.φ :=
    IsPullback.of_bot (by rw [Over.w, Over.w]; exact pm) sq.symm pn₂
  have q : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) n₂.toSABMap.φ :=
    ⟨⟨MorphismProperty.of_isPullback pn₂.flip hS,
      MorphismProperty.of_isPullback pn₂.flip (inferInstance : Flat π)⟩,
      MorphismProperty.of_isPullback pn₂.flip hQ⟩
  have hEt : Etale ψ.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale) P.flip q hψ.1.2.2.1
  haveI : IsFinite ψ'.left := hψ.1.2.1
  haveI : IsAffineHom ψ.left := by
    refine GlobalTheory.isAffineHom_of_isAffineHom_pullback_snd_of_fpqc _ _ _ ψ.left n₂.toSABMap.φ q.1.1 q.1.2 q.2 ?_
    rw [← P.isoPullback_inv_snd]
    infer_instance
  haveI := o₂.proper
  haveI : IsProper (ψ.left ≫ o₂.t.G.hom) := by rw [Over.w]; exact o.proper
  haveI : IsProper ψ.left := IsProper.of_comp ψ.left o₂.t.G.hom
  have hFin : IsFinite ψ.left := IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  obtain ⟨r₁, r₂⟩ := GlobalTheory.isIsog_of_surjective_baseChange E H D l p S S' s _ π o o₂ o' o₂' m n₂ ψ ψ' hS sq hψ hFin hEt
  exact ⟨o₂, ψ, r₁, r₂ K hker⟩
end GlobalTheory.HkFam
