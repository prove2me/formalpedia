-- Prove2me | solution 1 for GlobalTheory.FlagMod.thRel_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:28:55.863035+00:00
-- url     : https://prove2.me/submissions/691cf50f-6583-4d10-b203-5809a2e28bb7

import Mathlib
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AppLEInjective
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Theorems.hex_7a.hex_7b.Thm_GlobalTheory_FlagMod_ev_appTop
import Theorems.hex_34.hex_02.Thm_GlobalTheory_FlagMod_spMap_ev_top
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_FlagMod_isoMaps_secMul
import Theorems.hex_08.hex_72.Thm_GlobalTheory_FlagMod_ev_res_secMul
import Theorems.hex_7a.hex_c0.Thm_GlobalTheory_FlagMod_appLE_res_appTop
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S T : Type} [CommRing S] [CommRing T]
namespace GlobalTheory.FlagMod
theorem _root_.solution (M M' : GChart Y) {x : Sp S ⟶ Y.X} (hh : ⊤ ≤ x ⁻¹ᵁ (M.U ⊓ M'.U)) {x₀ : Sp S ⟶ Xo.X}
    {t' : SAB H (Sp S)} (m1 : SABMap t' Xo.univ.t x₀) (m2 : SABMap t' Y.t x) {s : LB.Sec (PPx x₀)}
    (hs : ThRel m1 m2 M.U M.θ s) : ThRel m1 m2 M'.U M'.θ
      (secMul ((fst (Over.mk x₀) Xo.univ.t.G).left.appTop.hom (toΓ S (ev x _ hh (thRat M M')))) s) := by
  have hw : m2.φ ≫ Y.t.G.hom = t'.G.hom ≫ x := m2.cart.1.w
  obtain ⟨w1, w2, σ, s1, r1, r2, i1, a, d⟩ := hs
  refine ⟨w1, w2, secMul (t'.G.hom.appTop.hom (toΓ S (ev x _ hh (thRat M M')))) σ, secMul _ s1, r1, r2,
    isoMaps_secMul w1 i1 _, fun j k W h₁ h₂ => ?_, fun g g1 g2 j hj => ?_⟩
  · have h₁' : W ≤ m2.φ ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ M.U ⊓ Y.t.PP.L.U j) := fun q hq =>
      ⟨by
        show (m2.φ ≫ Y.t.G.hom) q ∈ M.U
        rw [hw]
        exact (hh (Set.mem_univ (t'.G.hom q))).1, (h₁ hq).2⟩
    refine ext_ev fun T _ r hr => ?_
    have e1 := congrArg (ev r W hr) (a j k W h₁' h₂)
    have hx : (r ≫ m2.φ) ≫ Y.t.G.hom = spMap ((ev (r ≫ t'.G.hom) ⊤ le_top).comp (toΓ S)) ≫ x := by
      rw [spMap_ev_top, Category.assoc, hw, Category.assoc]
    have hm : ⊤ ≤ ((r ≫ m2.φ) ≫ Y.t.G.hom) ⁻¹ᵁ (M.U ⊓ M'.U) := by rw [hx]; exact le_preimage_comp _ hh
    have e2 := ev_thRat M M' (r ≫ m2.φ) j (le_preimage_map _ h₁' hr) (le_preimage_map _ h₁ hr) hm
    rw [ev_appLE r _ h₁' hr (le_preimage_map _ h₁' hr)] at e1
    rw [ev_congr hx _ hm (le_preimage_comp _ hh), ev_spMap _ x _ hh, e1] at e2
    rw [ev_appLE r _ h₁ hr (le_preimage_map _ h₁ hr), e2, map_mul, map_mul, ev_res_secMul, ev_appTop]
    exact mul_left_comm _ _ _
  · exact (congrArg₂ (· * ·) (appLE_res_appTop g _ _ g2 hj _) (d g g1 g2 j hj)).trans (map_mul _ _ _).symm
end GlobalTheory.FlagMod
