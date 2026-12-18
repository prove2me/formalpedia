-- Prove2me | solution 1 for GlobalTheory.GSep.FrameUniq.frame_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:04:21.06334+00:00
-- url     : https://prove2.me/submissions/01e8ec7b-04a1-4acd-bbcf-9d9fed4d29c5

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_YKThNeZero
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorsionFrameUnique
import Theorems.hex_b3.hex_fb.Thm_GlobalTheory_GSep_FrameUniq_exists_ratio
import Theorems.hex_09.hex_87.Thm_P2M_GlobalTheory_GSep_FrameUniq_coef_congr__7f097501a8c8
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_19.hex_0f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_ratio
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_AdicSum_sumF_calculus
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_AmpleDominates_exists_sec_ne_zero
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_21.hex_9c.Thm_GlobalTheory_CoordReduction_exists_ratio
import Theorems.hex_05.hex_38.Thm_GlobalTheory_EquivDesc_exists_ratio
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_42.hex_56.Thm_GlobalTheory_Ex_CoordSeries_exists_frm_pow
import Theorems.hex_31.hex_90.Thm_GlobalTheory_FamFree_exists_sec_ne_zero
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_FieldDescentGen_exists_ratio
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_GoodPoint_exists_ratio
import Theorems.hex_6f.hex_7f.Thm_GlobalTheory_GraphVolume_exists_sec_ne_zero
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_IsoDesc_IsQuot_exists_ratio
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_90.hex_90.Thm_GlobalTheory_NilGen_exists_ratio
import Theorems.hex_af.hex_69.Thm_GlobalTheory_PeriodBalance_cst_eq
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_PolSection_exists_sec_ne_zero
import Theorems.hex_77.hex_66.Thm_GlobalTheory_PreUnifLocal_exists_ratio
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PreUnif_exists_ratio
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_PrimSec_cst_eq
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_PsiExists_exists_ratio
import Theorems.hex_bf.hex_28.Thm_GlobalTheory_PsiScalUnit_exists_ratio
import Theorems.hex_76.hex_24.Thm_GlobalTheory_QkPairing_exists_ratio
import Theorems.hex_32.hex_23.Thm_GlobalTheory_RankBundle_exists_ratio
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_RigidLinearisation_exists_ratio
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_SS_OrdTwist_exists_ratio
import Theorems.hex_a0.hex_db.Thm_GlobalTheory_SaturatedSections_cst_eq
import Theorems.hex_74.hex_7d.Thm_GlobalTheory_SectionKernel_cst_eq
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_89.hex_9a.Thm_GlobalTheory_SpecialAmple_exists_sec_ne_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_b2.hex_85.Thm_GlobalTheory_ThetaIntegral_exists_sec_ne_zero
import Theorems.hex_8f.hex_10.Thm_GlobalTheory_ThetaLocal_exists_ratio
import Theorems.hex_37.hex_a7.Thm_GlobalTheory_ThetaSpecialise_exists_ratio
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorsionZero_exists_ratio
import Theorems.hex_97.hex_e1.Thm_GlobalTheory_TorusCube_exists_ratio
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_TripleMap_exists_ratio
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_fc.hex_1b.Thm_GlobalTheory_UT_NonVan_exists_sec_ne_zero
import Theorems.hex_f0.hex_1b.Thm_GlobalTheory_UT_PhiMul_exists_frm_pow
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_UT_SymLiftPhi_exists_ratio
import Theorems.hex_2a.hex_be.Thm_GlobalTheory_UT_TorsionValue_coef_scale
import Theorems.hex_91.hex_1b.Thm_GlobalTheory_UT_TorsionValue_exists_frm_pow
import Theorems.hex_dc.hex_ca.Thm_GlobalTheory_UT_TorsionValue_exists_frm_scale
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_UU_IntGen_exists_ratio
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_Unif_RigidifyIso_exists_ratio
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_VeryAmplePow_exists_ratio
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.FrameUniq
namespace GlobalTheory.GSep.FrameUniq
theorem _root_.solution : ∀ (I : Type) (X₁ : GlobalTheory.GSep.GSet) (z₁ : X₁.M.Z) (act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (Y : Type) [AddCommGroup Y] (t : Y → V) (δ : I → Y → Y) (𝔪 : GlobalTheory.GSep.GMem X₁ z₁ act V ev Y t δ) (w₀ : W0 𝔪.U.toUnifPre) (x : TFK (R := V) (FractionRing V) ⟶ 𝔪.A.A) (fr : FrAt x)
  (g g₂ : GtPtF 𝔪.D.toPre (FractionRing V)) (w : Frm 𝔪.D.toPre (FractionRing V) 1 g.b) (w₂ : Frm 𝔪.D.toPre (FractionRing V) 1 g₂.b),
  w₀.IsGen → fr.IsGen →
  (∃ o, GtPtF.IsNsmul (X₁.S.r * X₁.S.N) g o ∧ o.IsZero) → w.IsGen → 𝔪.Over' w₀ g w x fr →
  (∃ o, GtPtF.IsNsmul (X₁.S.r * X₁.S.N) g₂ o ∧ o.IsZero) → w₂.IsGen → 𝔪.Over' w₀ g₂ w₂ x fr →
  g₂.b = g.b → (∀ χ z J, Good 𝔪.D.toPre.P.L z J → val (g₂.s χ) (𝟙 _) z J = val (g.s χ) (𝟙 _) z J) →
  ∀ z J, Good 𝔪.D.toPre.P.L z J → val w₂ (𝟙 _) z J = val w (𝟙 _) z J := by
  intro I X₁ z₁ act V _ _ _ ev Y _ t δ 𝔪 w₀ x fr g g₂ w w₂ hw₀ hfr _ hw hO _ hw₂ hO₂ hb hs
  have hadm : AdmBase V (maximalIdeal V) := ⟨𝔪.cn.1, inferInstance, 𝔪.cn.2.1, 𝔪.cn.2.2.1⟩
  obtain ⟨c, hc, hcv⟩ := exists_ratio hb hw hw₂
  have pow_one_of : ∀ k : ℕ, 4 ≤ k → c ^ k = 1 := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    obtain ⟨wk, hwkg, hwk⟩ := TorsionValue.exists_frm_pow w hw k
    obtain ⟨wk₂, hwk₂g, hwk₂⟩ := TorsionValue.exists_frm_pow w₂ hw₂ k
    obtain ⟨w', hw'g, hw'⟩ := TorsionValue.exists_frm_scale wk hwkg (pow_ne_zero k hc)
    obtain ⟨th, a, ha0, ha⟩ := GlobalTheory.UT.NonVan.exists_sec_ne_zero GlobalTheory.firstFiveLaws V 𝔪.A (FractionRing V) k hk x fr hfr
    obtain ⟨e, he⟩ := GlobalTheory.exists_linearEquiv_expandsF GlobalTheory.globalFns_holds 𝔪.U (FractionRing V) (k := k) hk1 w₀ hw₀
    have hexp : 𝔪.U.ExpandsF (FractionRing V) k w₀ th (e th) := (he th _).2 rfl
    have H1 := hO k hk1 wk hwk hwkg th (e th) a hexp ha
    have H2 := hO₂ k hk1 wk₂ hwk₂ hwk₂g th (e th) a hexp ha
    have hv : ∀ z J, Good 𝔪.D.toPre.P.L z J → val wk₂ (𝟙 _) z J = val w' (𝟙 _) z J := by
      intro z J hJ
      apply Units.ext
      rw [hwk₂ z J hJ, hw' z J hJ, hwk z J hJ, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hcv z J hJ, mul_pow,
        cst_eq, cst_eq, map_pow]
    have e2 : coef (e th) g₂ wk₂ = fun χ => c ^ k * coef (e th) g wk χ := funext fun χ => by
      rw [coef_congr' hw'g hb hs hv, TorsionValue.coef_scale hwkg hw' (e th) χ]
    rw [e2] at H2
    have hl := ((GlobalTheory.AdicSum.sumF_calculus V (maximalIdeal V) hadm (FractionRing V) _ (coef (e th) g wk)
      (coef (e th) g wk) a a).2.1 H1 H1 (c ^ k - 1))
    have ee : (fun χ => (c ^ k - 1) * coef (e th) g wk χ + coef (e th) g wk χ) = fun χ => c ^ k * coef (e th) g wk χ :=
      funext fun χ => by ring
    rw [ee] at hl
    have := (GlobalTheory.AdicSum.sumF_calculus V (maximalIdeal V) hadm (FractionRing V) _ _ (coef (e th) g wk) a
      ((c ^ k - 1) * a + a)).1 H2 hl
    have h0 : (c ^ k - 1) * a = 0 := by linear_combination -this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right ha0)
  have h4 := pow_one_of 4 le_rfl
  have h5 := pow_one_of 5 (by norm_num)
  have hc1 : c = 1 := by linear_combination (-c) * h4 + h5
  intro z J hJ
  apply Units.ext
  rw [hcv z J hJ, hc1, cst_eq, map_one, _root_.one_mul]
end GlobalTheory.GSep.FrameUniq
