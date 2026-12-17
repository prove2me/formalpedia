-- Prove2me | solution 1 for GlobalTheory.ShFam.Horiz.carriedC_flagTor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:40:21.621121+00:00
-- url     : https://prove2.me/submissions/379cb4b6-7387-4be9-b0a8-12dcdbbf19c0

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_18.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NoBase
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
import Theorems.hex_f9.hex_74.Thm_GlobalTheory_ShFam_Horiz_carries_of_frameCast
import Theorems.hex_63.hex_c8.Thm_GlobalTheory_ShFam_Horiz_mem_comp_of_over
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_UnifComp_exists_equiv_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_57.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_noBase_dom_nonempty
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
namespace GlobalTheory.ShFam.Horiz
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (σ : c.F →+* ℂ) (N : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ N) (Φ : FlagTor Z e U), Formalism.L2.PjFree.GoodEmb c σ → Formalism.L2.PjFree.IsUnf U → FnAlgClosed Xo c → ∀ k (y : (U.X k).dom), CarriedC (Φ.C k) (U.un k y) := by
  intro E _ _ _ H Dw l Xo c O _ β Z F _ _ e σ N U Φ hσ hU hF k y
  have hne : ∀ k, (U.X k).dom.Nonempty := fun k => ReciprocityTheory.ChartRestriction.G.PullbackSections.noBase_dom_nonempty (U.X k)
  obtain ⟨q, hq⟩ := GlobalTheory.UnifComp.exists_equiv_comp E H Dw l Xo c σ N U hσ hU hne hF
  let s : Sp (CAt σ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  have claim : ∀ i (w : (Φ.C i).Y.X) (ξ : Xo.XF c), (Φ.C i).π w = Z.jQ ξ → ξ ∈ (q i).1 := by
    intro i w ξ h
    obtain ⟨x₀, hx₀⟩ := hne i
    obtain ⟨w₁, hw₁⟩ := Φ.label i ⟨x₀, hx₀⟩ s
    rw [Scheme.Hom.comp_apply] at hw₁
    exact mem_comp_of_over (Φ.C i) hw₁ h (q i) (hq i ⟨x₀, hx₀⟩ s)
  let P := U.un k y
  let a := cxOf Z P
  obtain ⟨⟨i, p⟩, ⟨hp, hc⟩, -⟩ := Φ.lifts ℂ σ a.1.1 a.1.2 a.2
  have hs : GlobalTheory.AllWt.ptF (S := CAt σ) P s ∈ (q i).1 := by
    have hp' : p ≫ (Φ.C i).π = GlobalTheory.AllWt.ptF (S := CAt σ) P ≫ Z.jQ := hp
    have h1 : (p ≫ (Φ.C i).π) s = (GlobalTheory.AllWt.ptF (S := CAt σ) P ≫ Z.jQ) s := congrArg (fun f => f s) hp'
    exact claim i (p s) _ (((Scheme.Hom.comp_apply _ _ _).symm.trans h1).trans (Scheme.Hom.comp_apply _ _ _))
  obtain rfl : i = k := by
    by_contra hik
    exact Set.disjoint_left.1 (CompSplitPfD.cspD_comp_disj Xo c (q i) (q k) (fun h => hik (q.injective h))) hs (hq k y s)
  letI := σ.toAlgebra
  unfold CarriedC Carried
  exact ⟨p, hp, carries_of_frameCast (Φ.C i) (Category.assoc _ _ _).symm hc⟩
end GlobalTheory.ShFam.Horiz
