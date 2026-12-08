-- Prove2me | solution 2 for GlobalTheory.ClsVal.isThClsD_mem_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:37:17.860354+00:00
-- url     : https://prove2.me/submissions/b502ff53-efbc-4f3c-88ca-9b04ecfc5631

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HalfIntegralGeneratorAddConjEqOne
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemSSOfEqSumThP
import Definitions.hex_e3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InjectiveOfKerCountable
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaClassSumDominantWeightIsCuspForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ed.Thm_Formalism_L2_PjFree_holCusp_mem_holSub
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_87.hex_68.Thm_Formalism_L2_Pj_holCusp_mem_holSub
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_ClsVal_exists_cvIs
import Theorems.hex_02.hex_f3.Thm_GlobalTheory_ClsVal_rdU_eq_const_mul_clsSum
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_db.hex_55.Thm_GlobalTheory_Dict_CuspSum_mem_SS_of_eq_sum_thP
import Theorems.hex_03.hex_39.Thm_GlobalTheory_Dict_DualMark_dual_marking
import Theorems.hex_b3.hex_47.Thm_GlobalTheory_Dict_GenLatCmp_genLat_vset
import Theorems.hex_5f.hex_72.Thm_GlobalTheory_Dict_Lift_anFib_lift
import Theorems.hex_37.hex_39.Thm_GlobalTheory_Dict_ShortRead_halfIntegralGenerator_add_conj_eq_one
import Theorems.hex_ee.hex_fa.Thm_GlobalTheory_Dict_ShortRead_sb_gphi
import Theorems.hex_32.hex_7d.Thm_GlobalTheory_Dict_ShortRead_sb_smul
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_Dict_exists_unitFr_rmul
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Dict_uw_anFib
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_e4.hex_da.Thm_P2M_GlobalTheory_Dict_ShortRead_theta_smul__57d6050f0e9b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal
namespace GlobalTheory.ClsVal
theorem _root_.solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Formalism.L2.PjFree.Unf Xo c σ r), 1 ≤ r → (∀ σ, GoodEmb c σ → Formalism.L2.PjFree.IsUnf (U σ)) → l.A = 1 → d.IsLev → d.l₂.A = 1 → (∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) → UnitC d → ∀ (Cl : Type) [Fintype Cl] (w : Cl → (Fin n → LevQ Dw d.l₂) → c.F) (La : Cl → GenLat E n) (Nc gam : Cl → ℕ) (vol : c.F) (ep : Cl → c.F) (Vs : Type) [AddCommGroup Vs] [Module c.F Vs] (io : Vs →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (xs : Cl → Vs) (a : (E →+* ℂ) × ℕ → ℕ), Dom a n → LastPos Dw a → LatsOK d.l₂.M La Nc → (∀ j, io (xs j) ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))) → ∀ f ∈ sec Xo c a n, IsThClsD Xo c d w La Nc gam vol ep io xs f → f ∈ Formalism.L2.PjFree.cusp Xo c U a n := by
  intro hci E _ _ _ H Dw l Xo c n d r U hr1 hU hA hlev hA₂ hnab hunit Cl _ w La Nc gam vol ep Vs _ _ io xs a hD hL
    hLat hP f hsec hcls
  refine (Formalism.L2.PjFree.mem_cusp Xo c U a n f).2
    ⟨hsec, fun σ hσ => Formalism.L2.PjFree.holCusp_mem_holSub _ _ fun k => ?_⟩
  have hu := hU σ hσ
  obtain ⟨W⟩ := nonempty_uw hu
  letI : Algebra c.F ℂ := σ.toAlgebra
  letI A₂ : Algebra d.c₂.F ℂ := (σ.comp (d.eF.symm : d.c₂.F →+* c.F)).toAlgebra
  have halg : ∀ t : c.F, algebraMap d.c₂.F ℂ (d.eF t) = algebraMap c.F ℂ t := fun t => by
    change σ (d.eF.symm (d.eF t)) = σ t
    rw [AlgEquiv.symm_apply_apply]
  have hσ₂ : GoodEmb d.c₂ (algebraMap d.c₂.F ℂ) := by
    have h1 : d.eF (IntermediateField.inclusion c.le (baseKA l).ρ) =
        IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ := Subtype.ext rfl
    change algebraMap d.c₂.F ℂ (IntermediateField.inclusion d.c₂.le (baseKA d.l₂).ρ) = _
    rw [← h1, halg]
    exact hσ
  have hn : Even n := hD.2
  have hsd := (uw_lattice E H Dw l Xo c σ r (U σ) hσ hu hr1 W k).2.1
  obtain ⟨Dc, hDe, hk⟩ := exists_dic E H Dw l c σ r W.g n ((U σ).X k) a W.e hσ hu.1 (hu.2.1 k).1
    (hu.2.1 k).2 hsd hD
  have hw : IsIntegral ℤ (H.w0 : E) := H.w0.isIntegral_coe
  have hw' := ShortRead.halfIntegralGenerator_add_conj_eq_one H
  have hM : 0 < d.l₂.M := lt_of_lt_of_le (by norm_num) d.l₂.three_le
  have hN : ∀ j, 0 < Nc j := fun j => (hLat j).2.2.1.pos
  have hΛ : ∀ j, (La j).La ∈ Vset E n d.l₂.M := fun j =>
    (GenLatCmp.genLat_vset E n (La j).La).2.1 _ (Nc j) hM (hLat j).1 (hLat j).2.1 (hLat j).2.2
  obtain ⟨v, hv⟩ :=
    (TensVac.vacua E r _ _ Dc.bas Dc.idx n Dc.sympl hn _ hw hw' _ hsd 1 _ (Base.stdL_mem_Vset n 1)).1

  obtain ⟨x₁, hx₁⟩ := (GlobalTheory.frames_isConnected E r ((U σ).X k)).nonempty
  obtain ⟨b, -, hx, hux⟩ := exists_unitFr_rmul ((U σ).X k) hx₁
  obtain ⟨A, hAm, -⟩ := uw_anFib E H Dw l Xo c σ r (U σ) hσ hu hr1 W k Dc.bas Dc.idx Dc.sympl
    (hDe ▸ Dc.per_eq) (hDe ▸ Dc.ty_eq) ⟨_, hx⟩ hux
  obtain ⟨y₂, hy₂⟩ := hlev.2.2.2.2.2.2.1 ℂ halg (unC (U σ) k ⟨_, hx⟩)
  obtain ⟨A₂', -, mk₂, hmk₂, hA₂', hover⟩ := Lift.anFib_lift E H Dw l Xo c n d halg hlev r _ _ Dc.bas Dc.idx W.e _ _
    _ A Dc.sympl hx hsd y₂ hy₂ _ hAm
  choose Y hY using fun j => (DualMark.dual_marking E H Dw d.l₂ r _ _ mk₂ _ hsd hmk₂
    (Complex.isPrimitiveRoot_exp _ hM.ne')).2.2.2.2 n (Nc j) (hN j)
  obtain ⟨cv, hcv, hcvI⟩ := GlobalTheory.ClsVal.exists_cvIs E H Dw l Xo c n d hσ₂ hA₂ hlev.2.2.2.2.2.2.2.1 hunit r W.g ((U σ).X k)
    Dc.bas Dc.idx W.e _ hr1 Dc.sympl hsd
  obtain ⟨C, -, -, hC⟩ := GlobalTheory.ClsVal.rdU_eq_const_mul_clsSum hci E H Dw l Xo c σ r (U σ) hσ hu hr1 hA W k n a hD Dc hDe v hv
  have hrd := hC d halg hlev hA₂ hnab cv hcv hcvI mk₂ hmk₂ hover
    (fun _ => Or.inr ⟨⟨_, hx⟩, y₂, A₂', hy₂, hA₂'⟩) Cl w La Nc gam vol ep Vs io xs hLat hP Y hY f hsec hcls
  have hG := fun j => ShortRead.sb_gphi Dc.idx Dc.sympl hn hw hw' hsd (hΛ j) hv.1 (fun q => σ (w j q)) (Y j)
  have hwt : Formalism.L2.PjFree.laU (U σ) a n k = wtOf ((U σ).X k) Dc.hr Dc.k Dc.k' n := Dc.wt_eq.symm
  have hs := hu.2.2.2.2.1 a n hD f hsec k
  rw [hwt] at hs ⊢
  refine CuspSum.mem_SS_of_eq_sum_thP E r ((U σ).X k) W.g Dw.p Dc.hr Dc.bas Dc.idx n Dc.sympl hn Dc.k Dc.k' ?_ Cl
    _ _ (fun j => ShortRead.sb_smul (C * cv mk₂ * σ (vol * ((gam j : c.F))⁻¹ * ep j *
      ((((La j).mIdx (Nc j) r : c.F))⁻¹ * ((Nat.card (Fin n → LevQ Dw d.l₂) : c.F))⁻¹ *
        ((La j).zCard (Nc j) r : c.F)))) (hG j))
    (fun j => Dc.mem _ (hP j)) _ (fun x hx => ?_) hs.2.2
  · rcases Nat.eq_zero_or_pos Dw.p with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (hk hL h0)
  · rw [hrd x hx, clsSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ShortRead.theta_smul₂ Dc.hr Dc.idx Dc.sympl hn (hG j) (Dc.mem _ (hP j)) hx, mul_assoc (C * cv mk₂)]
end GlobalTheory.ClsVal
