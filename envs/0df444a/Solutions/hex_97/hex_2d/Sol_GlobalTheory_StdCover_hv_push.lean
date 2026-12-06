-- Prove2me | solution 1 for GlobalTheory.StdCover.hv_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:44:20.766521+00:00
-- url     : https://prove2.me/submissions/dfc214ca-4966-49a1-b429-f72428f15f7d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_3e.hex_ed.Thm_Formalism_L2_Pj_isPrim_iff
import Theorems.hex_7a.hex_03.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_const_ad
import Theorems.hex_4b.hex_8e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_isAbelianScheme_univ
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_09.hex_d4.Thm_GlobalTheory_ChartPush_const_ad
import Theorems.hex_4c.hex_59.Thm_GlobalTheory_ChartPush_exists_frRel
import Theorems.hex_d3.hex_27.Thm_GlobalTheory_ChartPush_isChart_push
import Theorems.hex_ad.hex_77.Thm_GlobalTheory_ChartPush_isFrame_push
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_ChartPush_isGerm_push
import Theorems.hex_30.hex_c2.Thm_GlobalTheory_ChartPush_rig_push
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_PlaceInt_hv_eq_chartVal
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_7f.hex_cd.Thm_GlobalTheory_SemiRigid_globalFns
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}
open GlobalTheory.ChartPush
set_option maxHeartbeats 800000
namespace GlobalTheory.StdCover
theorem _root_.solution [StarRing (𝓞 E)] {nab : NabV Xo c} {nab₂ : NabV Xo₂ c₂} (hn : IsNab Xo c nab)
    (hn₂ : IsNab Xo₂ c₂ nab₂) {ρ : Xo₂.X ⟶ Xo.X} (ν : SABMap Xo₂.univ.t Xo.univ.t ρ) {S : Type} [Field S]
    [Algebra c.F S] [Algebra c₂.F S] {y : FrPt Xo c S} {y₂ : FrPt Xo₂ c₂ S} {pm : Gx y₂.x ⟶ Gx y.x}
    {w : LB.Iso Xo₂.univ.t.PP.L (Xo.univ.t.PP.L.pull ν.cm.F)} (h0 : y₂.x ≫ ρ = y.x)
    (p₁ : pm ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = (fst (Over.mk y₂.x) Xo₂.univ.t.G).left)
    (p₂ : pm ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = (snd (Over.mk y₂.x) Xo₂.univ.t.G).left ≫ ν.φ)
    (hw : w.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec Xo₂.univ.t.G) (fun _ => 1)) Xo₂.univ.t.PP.rig
      (ν.cm.rigPull Xo.univ.t.PP.L Xo.univ.t.PP.rig))
    (hu : ∀ τ i, y₂.u τ i ≫ ν.φ = y.u τ i) (f : c.F →+* c₂.F)
    (hf : ∀ a, algebraMap c₂.F S (f a) = algebraMap c.F S a) {n : ℕ} {a : (E →+* ℂ) × ℕ → ℕ}
    {P : MvPolynomial (LtN Dw n) c.F} (hP : P ∈ HH c a n) (k : ℕ) (b : ℤ) (hb : b = k)
    (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L b (ptO Xo y.x)))
    (F₂ : Fin n → LB.Sec (LPow Xo₂.univ.t.G Xo₂.univ.t.PP.L b (ptO Xo₂ y₂.x)))
    (hF : ∀ i, TranslMove.SecRel (T := ptO Xo₂ y₂.x) (T₀ := ptO Xo y.x) w pm (F i) (F₂ i)) :
    ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) * ∏ i, nab y b (F i) (colOf m i) =
      ∑ m ∈ (MvPolynomial.map f P).support, algebraMap c₂.F S ((MvPolynomial.map f P).coeff m) *
        ∏ i, nab₂ y₂ b (F₂ i) (colOf m i) := by
  subst hb
  let _ : Algebra ℚ S := ((algebraMap c.F S).comp (algebraMap ℚ c.F)).toAlgebra
  have hG : GlobalFnsSt := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  obtain ⟨w', hw', hr', hcub⟩ := ν.lin
  obtain rfl : w = w' := rigidified_iso_unique hG (UnivPol.pol Xo₂) Xo.univ.t.PP.isLB ν.φ w w' hw hw' _ _ hr hr'
  obtain ⟨C, hex, hpin⟩ := hn₂.2 S y₂
  obtain ⟨C', -, -⟩ := hn.2 S y
  choose g hg using fun i => hex k (F₂ i)
  have hA := isAbelianScheme_univ Xo₂
  have hc := (isChart_iff y₂ C.d C.B.G.F C.B.A.act C.uvec C.x).1 C.chart
  have hfr := (isFrame_iff y₂ C.d C.x _ _ _ _ _ _ C.e).1 C.frame
  have hP₂ := (isPrim_iff C.wP).1 C.prim
  have hP₁ := (isPrim_iff C'.wP).1 C'.prim
  have hc₁ := isChart_push (ν := ν) h0 hc
  have hx : ∀ m, (C.x m).left ≫ ν.φ = (pu ν h0 _ (C.x m)).left := fun _ => rfl
  obtain ⟨e, he₀, he⟩ := exists_frRel (x := fun m => pu ν h0 _ (C.x m)) hw hx C.e hfr.gen
  have g₁ := isFrame_push hG hA hw hcub hc hx he he₀ (const_ad C.B) hfr
  have r₀ : LB.Gen.Corr Xo₂.univ.t.PP.L _ _ _ _ (LB.pullGen Xo₂.univ.t.PP.L _ _
      (eLG Xo₂.univ.t y₂.x C.d C.x C.B.A.act C.e C.wP 0)
        (homAt y₂.x (jetAug : Jet S (Fin 1 × Fin C.d) 0 →ₐ[S] S)).left)
      (rigT Xo₂.univ.t.G Xo₂.univ.t.PP.L Xo₂.univ.t.PP.rig (overAt y₂.x S) 1) := C.rig0
  have g₂ := rig_push hG hA hw h0 hr hP₁ hP₂ hc hx he r₀
  have e₁ : (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2) = fun ℓ => y₂.u ℓ.1 ℓ.2 ≫ ν.φ := funext fun ℓ => (hu _ _).symm
  have h₁ : IsChart y C.d C.B.G.F C.B.A.act C.uvec (fun m => pu ν h0 _ (C.x m)) := by
    refine (isChart_iff y C.d _ _ _ _).2 ?_
    rw [e₁]
    exact hc₁
  let C₁ : ChartAt Xo c y := ⟨C.d, C.B, C.uvec, fun m => pu ν h0 _ (C.x m), e, C'.wP, C.h, h₁,
    (isFrame_iff y C.d _ _ _ _ _ _ _ e).2 g₁, C'.prim, C.gauge, g₂⟩
  have hg₁ : ∀ i, IsGerm y C₁.d C₁.x C₁.B.A.act C₁.e C₁.wP k (F i) (g i) := fun i =>
    (isGerm_iff y C.d _ _ e _ k (F i) (g i)).2 (isGerm_push hG hA hw hr hP₁ hP₂ hc hc₁ hx he he₀ p₁ p₂
      (fun Z r z J J' hJ hJ' => (hF i Z r z J J' hJ hJ').trans (by rw [zpow_natCast]; rfl))
      ((isGerm_iff y₂ C.d _ _ _ _ k (F₂ i) (g i)).1 (hg i)))
  refine (GlobalTheory.PlaceInt.hv_eq_chartVal E H Dw l Xo c hn.1 nab hn S y C₁ k n F g hg₁ a P hP).trans ?_
  rw [MvPolynomial.support_map_of_injective P f.injective]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map, hf]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (hpin k (F₂ i) (g i) (hg i) (colOf m i)).symm)
end GlobalTheory.StdCover
