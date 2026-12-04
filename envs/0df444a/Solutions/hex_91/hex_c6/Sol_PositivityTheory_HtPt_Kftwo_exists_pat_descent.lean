-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.exists_pat_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:07.894112+00:00
-- url     : https://prove2.me/submissions/7f173454-cb1d-4eaa-8b9a-e0250163a1c3

import Mathlib
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_6f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTateIsoOfPeriods
import Definitions.hex_ab.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelStructureDescendsFieldExtension
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Definitions.hex_e8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsObjOfUniformisedTripleComplex
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_9f.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDatum
import Theorems.hex_5a.hex_f7.Thm_PositivityTheory_HtPt_Kftwo_exists_countable_algClosed
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_18.hex_c0.Thm_GlobalTheory_ActDescent_exists_oAct
import Theorems.hex_f4.hex_79.Thm_GlobalTheory_AmpleLocal_relAmple_of_locally
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_CM_EllComp_exists_isPolFibre_lift
import Theorems.hex_44.hex_9a.Thm_GlobalTheory_CM_EllComp_lbIso_pull_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c1.hex_3b.Thm_GlobalTheory_FieldBaseChange_flat_spMap
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_FieldBaseChange_surjective_spMap
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_52.hex_71.Thm_GlobalTheory_GenSpread_lbIso_pull_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_6b.hex_81.Thm_GlobalTheory_KeyCountableDescent_exists_polAV_descent
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_18.hex_cc.Thm_GlobalTheory_PolPull_pol_pull_of_relAmple_local
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_06.hex_5a.Thm_GlobalTheory_exists_triple_of_fieldExtension
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_eb.hex_95.Thm_GlobalTheory_morphism_descends_to_subring
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace PositivityTheory.HtPt.Kftwo
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] (T : GlobalTheory.CM.PAT H (Sp Ω)) :
    ∃ (K₀ : Subfield Ω) (T₀ : GlobalTheory.CM.PAT H (Sp K₀)) (φ : T.t.G.left ⟶ T₀.t.G.left), Countable K₀ ∧ IsAlgClosed K₀ ∧
      T₀.g = T.g ∧ IsGrpPullback T.t.G T₀.t.G (spMap K₀.subtype) φ ∧ LBIso T.t.PP.L (T₀.t.PP.L.pull φ) ∧
      ∀ a, (T.t.act.act a).left ≫ φ = φ ≫ (T₀.t.act.act a).left := by
  have hL := GlobalTheory.firstFiveLaws.1
  obtain ⟨R₁, _, _, P₁, j, hc₁, hG, hiso, hgg⟩ := GlobalTheory.KeyCountableDescent.exists_polAV_descent hL Ω T.pol
  have := P₁.isAb.proper
  have := P₁.isAb.smooth
  choose S hS using fun a : 𝓞 E => GlobalTheory.morphism_descends_to_subring Ω R₁ T.t.G.left P₁.A.left P₁.A.left T.t.G.hom
    P₁.A.hom P₁.A.hom j ((T.t.act.act a).left ≫ j) hG.1 (by
      have w : j ≫ P₁.A.hom = T.t.G.hom ≫ spMap R₁.subtype := hG.1.w
      rw [Category.assoc, w, ← Category.assoc, Over.w])
  have hcE : Countable (𝓞 E) := (RingOfIntegers.basis E).repr.injective.countable
  obtain ⟨K₀, hsub, hcK, hK⟩ := exists_countable_algClosed ((R₁ : Set Ω) ∪ ⋃ a, (S a : Set Ω))
    ((Set.countable_coe_iff.1 hc₁).union (Set.countable_iUnion fun a => (S a).countable_toSet))
  have h₁ : R₁ ≤ K₀.toSubring := fun x hx => hsub (Or.inl hx)
  let f : R₁ →+* K₀ := Subring.inclusion h₁
  obtain ⟨P₂, π, hπ⟩ := GlobalTheory.exists_isPolFibre hL.polBaseChange f P₁
  obtain ⟨ψ, hψ, hψ'⟩ := GlobalTheory.CM.EllComp.exists_isPolFibre_lift (g := K₀.subtype) (P'' := T.pol) (χ := j) hπ
    ⟨hgg, hG, hiso.symm⟩
  have hψG : IsGrpPullback T.t.G P₂.A (spMap K₀.subtype) ψ := hψ'.2.1
  have hfl := GlobalTheory.FieldBaseChange.flat_spMap K₀.subtype
  have hsj := GlobalTheory.FieldBaseChange.surjective_spMap K₀.subtype
  obtain ⟨r, hr⟩ := GlobalTheory.ActDescent.exists_oAct hψG T.t.act fun a => by
    obtain ⟨b, b₁, b₂⟩ := hS a K₀.toSubring h₁ (fun x hx => hsub (Or.inr (Set.mem_iUnion.2 ⟨a, hx⟩))) P₂.A.left P₂.A.hom
      π ψ hπ.2.1.1 hψ hψG.1.w
    have w : b ≫ P₁.A.hom = P₂.A.hom ≫ spMap f := b₂.trans hπ.2.1.1.w
    refine ⟨Over.homMk (hπ.2.1.1.lift b _ w) (hπ.2.1.1.lift_snd _ _ _), hπ.2.1.1.hom_ext ?_ ?_⟩
    · show _ = (ψ ≫ hπ.2.1.1.lift b _ w) ≫ π
      rw [Category.assoc, hψ, Category.assoc, IsPullback.lift_fst, b₁]
    · show _ = (ψ ≫ hπ.2.1.1.lift b _ w) ≫ _
      rw [Category.assoc, Category.assoc, IsPullback.lift_snd, hψG.1.w, ← Category.assoc, Over.w]
  obtain ⟨τ₀, e, he, heL, heact⟩ := GlobalTheory.exists_triple_of_fieldExtension hL E H K₀ Ω K₀.subtype T.t P₂.A ψ P₂.L r P₂.isAb
    hψG P₂.isLB hψ'.2.2.symm hr
  have hE := isGrpPullback_of_iso e
  obtain ⟨h₁', h₂, h₃⟩ := GlobalTheory.PolPull.pol_pull_of_relAmple_local GlobalTheory.AmpleLocal.relAmple_of_locally _ _ P₂.A τ₀.G _ _
    P₂.L τ₀.PP.L P₂.isLB τ₀.PP.isLB P₂.isAb hE heL
  have hs : Out.Sym τ₀.G τ₀.PP.L := by
    obtain ⟨-, w, hw, -⟩ := τ₀.sym
    exact fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff w).1 hw) _⟩
  have hd : SmoothOfRelativeDimension P₂.g τ₀.G.hom :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} P₂.g
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension P₂.g) hE.1 P₂.smoothDim
  have hinv : (ψ ≫ e.inv.left) ≫ e.hom.left = ψ := by
    rw [Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.comp_id]
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  refine ⟨K₀, ⟨τ₀, h₁', P₂.g, hd, hs, h₂ P₂.ample, h₃ P₂.ktriv⟩, ψ ≫ e.inv.left, hcK, hK, hψ'.1.symm,
    (hψG.comp (isGrpPullback_of_iso e.symm)).congr (Category.comp_id _) rfl, ?_, fun a => ?_⟩
  · refine LBIso.trans T.t.PP.isLB (pull_isLB P₂.isLB ψ) (pull_isLB τ₀.PP.isLB _) hψ'.2.2.symm ?_
    have := GlobalTheory.CM.EllComp.lbIso_pull_comp heL.symm (ψ ≫ e.inv.left)
    rwa [hinv] at this
  · have e₁ : r.act a ≫ e.inv = e.inv ≫ τ₀.act.act a := by
      rw [Iso.comp_inv_eq, Category.assoc, heact, Iso.inv_hom_id_assoc]
    show _ = (ψ ≫ e.inv.left) ≫ (τ₀.act.act a).left
    rw [← Category.assoc, hr, Category.assoc, Category.assoc, ← Over.comp_left, e₁, Over.comp_left]
end PositivityTheory.HtPt.Kftwo
