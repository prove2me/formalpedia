-- Prove2me | solution 2 for GlobalTheory.ShortLaws.lawsSh_of_pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:08:33.576918+00:00
-- url     : https://prove2.me/submissions/b51cbae1-08e8-46f4-a05a-e6b26ce6e7e0

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_BetaExistsOfNeOne
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_52.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCharacter
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitCOfFiniteCharacter
import Definitions.hex_9c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspFormStatement
import Definitions.hex_e4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeriesStatement
import Definitions.hex_1c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruenceStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SameSpaceOfLawsJ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b1.hex_c6.Thm_Formalism_HC_HostRaw_two_dvd_QS
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d9.hex_c9.Thm_Formalism_L2_Pj_shortNe0_of_t4Span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_68.hex_54.Thm_GlobalTheory_Dict_unitC_of_finite_character
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4f.hex_c7.Thm_GlobalTheory_Frames_algebraic_laws
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_c5.hex_23.Thm_GlobalTheory_RootOfUnityFn_exists_character
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_T_coreArithmeticGroup_contains_principalCongruence
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_T_cuspForms_le_span_shortThetaSeries
import Theorems.hex_13.hex_f6.Thm_GlobalTheory_T_short_thetaSeries_dominant_weight_isCuspForm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_81.hex_ec.Thm_GlobalTheory_TorsionTranslation_exists_character
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_09.hex_67.Thm_GlobalTheory_betaExists_of_ne_one
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_e2.hex_ca.Thm_GlobalTheory_moduliScheme_levelMaps_heckePoints
import Theorems.hex_3d.hex_3b.Thm_GlobalTheory_shortValTot_of_pinned
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta
open GlobalTheory GlobalTheory.ShortLaws
namespace GlobalTheory.ShortLaws
theorem _root_.solution (hC : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2) {D : D7} (T : Top D) (h : LawsP T) (hb : 0 < badN D)
    (hsp : ∀ j, InR D j → ∀ k k', ((T.U j T.σ₀).X k).Gm = ((T.U j T.σ₀).X k').Gm ∧
      ((T.U j T.σ₀).X k).ξ0 = ((T.U j T.σ₀).X k').ξ0)
    (p : ℕ) (hp : p = D.host.pde ∨ p = D.host.pde')
    (hd : ∀ j, InR D j → ∀ n, (T.dδ j n).pd = p ∧ (T.dδ j n).IsLev ∧ (T.dδ j n).l₂.A = 1 ∧
      (∃ _ : StarRing (𝓞 D.host.E), IsNab (T.dδ j n).Xo₂ (T.dδ j n).c₂ (T.dδ j n).nab₂) ∧
      (∃ m : ℕ, 0 < m ∧ (T.dδ j n).cδ ^ m = 1) ∧
      (∀ y : FrPt (T.dδ j n).Xo₂ (T.dδ j n).c₂ (CAt (T.dδ j n).c₂.F.val.toRingHom), ∃ a : (T.dδ j n).c₂.F,
        evR (T.dδ j n).Xo₂ (T.dδ j n).c₂ (T.dδ j n).cδ y =
          algebraMap (T.dδ j n).c₂.F (CAt (T.dδ j n).c₂.F.val.toRingHom) a) ∧
      ((T.Q.Dw j).p + (T.Q.Dw j).q ≤ n → ∃ ph ψ x₀, ψ ≠ 1 ∧ (T.dδ j n).PhiPin ph ψ x₀ ∧ (T.dδ j n).PsiTie ψ)) :
    LawsSh T := by
  have hM : LawsM T.toCore := h.toLawsCore.toLawsM
  obtain ⟨-, hA, -, -, -, -, hnum⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q hM.pins
  have hL : ReciprocityTheory.ChartRestriction.G.Out.Laws := GlobalTheory.firstFiveLaws.1
  have hr : ∀ j, InR D j → (T.Q.Dw j).p + (T.Q.Dw j).q = D.R.r := fun j hj => (hnum j hj).1
  have hr1 : ∀ j, InR D j → 1 ≤ (T.Q.Dw j).p + (T.Q.Dw j).q := fun j hj => (hr j hj).symm ▸ (hnum j hj).2.1
  have hb1 : badN D ≠ 1 := by
    have h2 : 2 ∣ badN D := by
      unfold badN
      exact ((D.host.two_dvd_QS.mul_right _).mul_right _).mul_right _
    omega
  have hroot : ∀ j, InR D j → ∀ n, ∃ (Cls : Type) (_ : CommGroup Cls) (_ : Finite Cls)
      (δ : Cls →* (T.dδ j n).c₂.Fˣ)
      (gdet : FrPt (T.dδ j n).Xo₂ (T.dδ j n).c₂ (CAt (T.dδ j n).c₂.F.val.toRingHom) → Cls),
      CMP (T.Q.Xo j) T.Q.c (T.dδ j n) _ Cls δ gdet false := by
    intro j hj n
    obtain ⟨-, hlev, -, -, ⟨m, hm, hm1⟩, hval, -⟩ := hd j hj n
    exact GlobalTheory.RootOfUnityFn.exists_character _ _ _ _ _ _ n (T.dδ j n) m hm hlev.2.2.2.2.2.2.2.1 hm1 hval
  have htot : ∀ j, InR D j → ∀ a n,
      ShortValTot (T.Q.Xo j) T.Q.c (T.nab j) (badN D) D.R.nV a n (T.dδ j n) := by
    intro j hj a n
    obtain ⟨-, hlev, hA2, hnab, -, -, hphi⟩ := hd j hj n
    refine GlobalTheory.shortValTot_of_pinned hL hC _ _ _ _ _ _ n (T.dδ j n)
      (GlobalTheory.moduliScheme_levelMaps_heckePoints.2 _ _ _ (hr1 j hj)).1 (hM.evalWD j hj) (h.allTest j hj)
      (GlobalTheory.Frames.algebraic_laws hL.secBaseChange _ _ _ _ _ _).2.2.1
      (GlobalTheory.Frames.allTest_of_secBaseChange hL.secBaseChange _ _ _ _ _ _) hlev (hA2.trans hA.symm) hnab ?_ _ _ _ a
    intro hn
    obtain ⟨ph, ψ, x₀, -, h1, h2⟩ := hphi hn
    exact ⟨ph, ψ, x₀, h1, h2⟩
  have hpin : ∀ j, InR D j → ∀ n, (T.Q.Dw j).p + (T.Q.Dw j).q ≤ n → ∃ ph ψ x₀, (T.dδ j n).PhiPin ph ψ x₀ := by
    intro j hj n hn
    obtain ⟨ph, ψ, x₀, -, h1, -⟩ := (hd j hj n).2.2.2.2.2.2 hn
    exact ⟨ph, ψ, x₀, h1⟩
  have hunit : ∀ j, InR D j → ∀ n, GlobalTheory.Dict.UnitC (T.dδ j n) := by
    intro j hj n
    obtain ⟨Cls, _, _, δ, gdet, hc⟩ := hroot j hj n
    exact GlobalTheory.Dict.unitC_of_finite_character _ _ _ _ _ _ _ _ Cls δ gdet (hr1 j hj) hc
  refine
    { beta := fun j _ n => GlobalTheory.betaExists_of_ne_one _ _ _ _ _ n _ hb1
      dLev := fun j hj n => (hd j hj n).2.1
      dNab := fun j hj n => (hd j hj n).2.2.2.1
      dPd := ⟨p, hp, fun j hj n => (hd j hj n).1⟩
      dPhi := fun j hj n hn => (hd j hj n).2.2.2.2.2.2 ((hr j hj).symm ▸ hn)
      dRoot := hroot
      shTot := fun j hj a n _ => htot j hj a n
      shCusp := fun j hj a n _ _ => GlobalTheory.T.short_thetaSeries_dominant_weight_isCuspForm hC D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c n (T.dδ j n)
        D.R.r (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) (hnum j hj).2.1 (fun σ hσ => hM.unf j hj σ hσ)
        (hd j hj n).2.1 (hd j hj n).2.2.2.1 (hunit j hj n) (hpin j hj n) (T.nab j) (badN D) D.R.nV a
      shNe := ?_ }
  intro j h1 h2
  have hj : InR D j := ⟨h1, h2.le⟩
  refine shortNe0_of_t4Span _ _ _ _ _ _ _ ?_
  refine GlobalTheory.T.cuspForms_le_span_shortThetaSeries hC D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c D.R.r
    (fun σ => Formalism.L2.PjFree.Unf.ofPj (T.U j σ)) T.σ₀ T.good_σ₀ (hM.unf j hj _ T.good_σ₀) (hnum j hj).2.1 hA
    (hsp j hj) ?_ (fun a n hdom k => hM.chiTriv j hj _ T.good_σ₀ a n hdom k) (T.nab j) (badN D) D.R.nV (T.dδ j) hb ?_
  · intro k ga hga hv
    refine GlobalTheory.T.coreArithmeticGroup_contains_principalCongruence D T.toCore h.toLawsCore j hj _ T.good_σ₀ k ga hga fun x hx => ?_
    obtain ⟨u, hu, he⟩ := hv x hx
    refine ⟨u, hu, ?_⟩
    rw [he, Nat.cast_smul_eq_nsmul]
    exact add_sub_cancel_left _ _
  · intro n
    refine ⟨(hd j hj n).2.1, (hd j hj n).2.2.2.1, hunit j hj n, ?_, hpin j hj n, fun a _ => htot j hj a n⟩
    rw [(hd j hj n).1]
    have := D.host.pde_mod
    rcases hp with rfl | rfl <;> omega
end GlobalTheory.ShortLaws
