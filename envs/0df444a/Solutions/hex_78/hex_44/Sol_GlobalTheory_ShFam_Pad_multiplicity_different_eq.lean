-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.multiplicity_different_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:26:32.479683+00:00
-- url     : https://prove2.me/submissions/3912acb4-3fd5-48c3-a0fa-c39ab51612cc

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_dc.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_diffExp
import Theorems.hex_4f.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_liesOver_span
import Theorems.hex_e3.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_span_nat_ne_bot
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℝ) = (eWL E w : ℝ) * vDiff E p := by
  classical
  haveI := Fact.mk hp
  have hd : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero E)
  obtain ⟨a, m, hm, hdisc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have h := ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.diffExp E p a m hp hm hdisc w.asIdeal w.isPrime hw
  haveI := ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.liesOver_span E p hp w.isPrime hw
  have hmap : Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 E)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have he : eWL E w = (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count w.asIdeal := by
    rw [eWL, Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (Ideal.span {(p : ℤ)}) w.asIdeal
      (by rw [hmap]; exact ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.span_nat_ne_bot p), hmap]
  have hv : padicValNat p (discr E).natAbs = a := by
    rw [hdisc, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have hE : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hD0 : differentIdeal ℤ (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
  rw [multiplicity_eq_count_normalizedFactors w.irreducible hD0, normalize_eq, he, vDiff, hv, ← mul_div_assoc,
    eq_div_iff hE, mul_comm _ (a : ℝ)]
  exact_mod_cast h
end GlobalTheory.ShFam.Pad
