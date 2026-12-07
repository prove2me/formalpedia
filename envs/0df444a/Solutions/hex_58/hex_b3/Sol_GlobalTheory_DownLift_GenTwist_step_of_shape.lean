-- Prove2me | solution 1 for GlobalTheory.DownLift.GenTwist.step_of_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:50.183359+00:00
-- url     : https://prove2.me/submissions/662db97e-aa5a-41a3-8b83-76697c27ac48

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalTranslatesSpanPrescribedCoefficientStatement
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanTranslatesConjugateHalfTwistPlaceStatement
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanOfCoefficientSpanStatement
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlaceStatement
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductDatumThetaHasShapeAdjointPlaceStatement
import Definitions.hex_21.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeisenbergSpanPreservesTypeRelationsStatement
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnderEqOfConj
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Definitions.hex_cf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunctionsTwistPlace
import Theorems.hex_a9.hex_fb.Thm_GlobalTheory_DownLift_GenTwist_suppAt_one
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_DownLift_GenTwist_suppAt_inv
import Theorems.hex_e9.hex_01.Thm_GlobalTheory_DownLift_GenTwist_om_form
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_eb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isHalf_actO
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_78.hex_55.Thm_GlobalTheory_HeckeParts_suppAt_inv
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_InertVac_actO_inv_actO
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_1d.hex_86.Thm_GlobalTheory_RatLattice_actO_inv_actO
import Theorems.hex_3b.hex_92.Thm_GlobalTheory_RatSubst_actO_inv_actO
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_SplitHecke_actO_inv_actO
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_c7.hex_0f.Thm_GlobalTheory_T_exists_localTranslatesSpan_prescribedCoefficient
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_T_localHeisenbergSpan_preserves_type_relations
import Theorems.hex_45.hex_f3.Thm_GlobalTheory_T_thetaFunction_mem_span_of_coefficientSpan
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_T_thetaShapeRelation_drop_splitPlace
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul
import Theorems.hex_59.hex_70.Thm_GlobalTheory_WeilUniq_suppAt_one
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_WeilVacMove_actO_inv_actO
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenTwist
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.DownLift.GenTwist
theorem _root_.solution (R : RealDat D A Ks) (hW : R.thP_ωP) (i : Fin D.R.m) (t : T)
    {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ Sb)
    {ε : AF D.host.F} {a : AE D} (ha : IsSplitIdem D a) (hε : IsPlaceIdem D v ε)
    (hae : a + cA D a = algebraMap (AF D.host.F) (AE D) ε)
    {ΛS : Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E)} (dS : IsSelfDualC (Vc D i) ΛS)
    (dT : IsSelfDualC (Wc D i) ΛT) (hth : IsThetaFunO R.ψ (Vc D i) (Wc D i) (R.vP i t))
    {Φ f : WO (Vc D i) (Wc D i) → ℂ} (hΦ : IsSBHalf a (latH (Vc D i) (Wc D i) ΛS ΛT) Φ)
    (hs : HasShape R.ψ (Vc D i) (Wc D i) a Φ (R.vP i t)) (hT : TypeIn R i t Sb f) (hC : CleanIn R i t Sb f)
    (hL : LikeOff R i t Sb f)
    (hsp : ∀ ℓ, InvForm R.ψ (Vc D i) (Wc D i) a ℓ →
      coef R.ψ (Vc D i) (Wc D i) a ℓ f ∈ Submodule.span ℂ (translT (Vc D i) (Wc D i) a Φ)) :
    f ∈ Submodule.span ℂ (StepGen R i t (dropPl Sb v)) := by
  have hψ := (hW i t).std
  refine GlobalTheory.T.thetaFunction_mem_span_of_coefficientSpan D R.ψ _ _ hψ a ha f hT.1 _ _ ?_ ?_ hsp
  · rintro _ ⟨g, f', h1, -, -, rfl⟩
    exact (hW i t).om_pres _ _ h1.1
  · rintro _ ⟨g, hg, rfl⟩ x₁ hx₁
    obtain ⟨f', hf', H⟩ := GlobalTheory.T.exists_localTranslatesSpan_prescribedCoefficient D R.ψ _ _ hψ ΛS ΛT dS dT a ha f hT.1 Φ hΦ x₁ hx₁
    obtain ⟨p1, p2, p3⟩ := GlobalTheory.T.localHeisenbergSpan_preserves_type_relations D G Pl0 T A Ks R hW i t Sb v hv ε a hε hae f hT hC hL f' hf'
    have p4 := GlobalTheory.T.thetaShapeRelation_drop_splitPlace D G Pl0 T A Ks R hψ i t Sb v ε a ha hε hae hth Φ f' hs
      (fun ℓ hℓ => ⟨_, fun x hx => (H ℓ hℓ x hx).trans (mul_comm _ _)⟩) p3
    have hg' : SuppAt a (Wc D i) g⁻¹ := suppAt_inv hg
    obtain ⟨s, hs0, E⟩ := om_form (hW i t) ha (suppAt_one a (Vc D i)) hg'
    refine ⟨s⁻¹ • R.ωP i t (1, g⁻¹) f', Submodule.smul_mem _ _ (Submodule.subset_span ⟨g⁻¹, f', p1, p2, p4, rfl⟩),
      fun ℓ hℓ x hx => ?_⟩
    have e := E ℓ hℓ f' p1.1 (actO _ _ 1 g x)
    have e' := GlobalTheory.SplitHecke.actO_inv_actO (S := Vc D i) (T := Wc D i) 1 g x
    rw [inv_one] at e'
    rw [e', H ℓ hℓ _ (GlobalTheory.SplitHecke.isHalf_actO 1 g hx)] at e
    rw [GlobalTheory.SplitScalar.heisO_smul, map_smul, smul_eq_mul, e, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
end GlobalTheory.DownLift.GenTwist
