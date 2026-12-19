-- Prove2me | solution 1 for GlobalTheory.Ord2.GwFin.finite_cocycles_restricted_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T18:00:26.5092+00:00
-- url     : https://prove2.me/submissions/809a81d7-f78e-4fbc-a60f-ec2c63b0d861

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobal
import Definitions.hex_0d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualMatrixMemCoefRingOfNorma
import Definitions.hex_e3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualEqOneOfMemKerUnramifiedQ
import Definitions.hex_e6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm
import Definitions.hex_00.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualCocyclesModPrimePowUnramifiedOutsideSBou
import Theorems.hex_38.hex_a8.Thm_GlobalTheory_Ord2_GwFin_contAction_repS
import Theorems.hex_20.hex_65.Thm_GlobalTheory_Ord2_GwFin_finite_cocycles_of_finite_h1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_c3.hex_8c.Thm_Formalism_FourierDecayAlt_P_S3x2_red_surjective
import Theorems.hex_4e.hex_b9.Thm_Formalism_FourierDecayAlt_P_S3x3_red_surjective
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_AddGraph_red_surjective
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b8.hex_1c.Thm_GlobalTheory_CoefEmbed_norm_le_one
import Theorems.hex_f8.hex_8f.Thm_GlobalTheory_Cyc_IsCyc_norm_le_one
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_GLp_Model_red_surjective
import Theorems.hex_a6.hex_be.Thm_GlobalTheory_GLp_red_surjective
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_c5.hex_51.Thm_GlobalTheory_LocalH1Finiteness_finite_cocycles_of_finite_h1
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_0b.hex_d3.Thm_GlobalTheory_MuTowerInj_red_surjective
import Theorems.hex_4e.hex_04.Thm_GlobalTheory_NonPowerRoot_norm_le_one
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_73.hex_02.Thm_GlobalTheory_NormSum_Denom_norm_le_one
import Theorems.hex_8b.hex_ba.Thm_GlobalTheory_Ord2_TwistTriv_red_eq_iff
import Theorems.hex_62.hex_12.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_le_one
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_8d.hex_82.Thm_GlobalTheory_ScalarNormBound_norm_le_one
import Theorems.hex_70.hex_8e.Thm_GlobalTheory_SemilocalBasis_red_surjective
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e2.hex_17.Thm_GlobalTheory_TiltAbs_norm_le_one
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_49.hex_2b.Thm_PIW_AdelicOrbitU_norm_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwFin
open GlobalTheory.Ord2.TwistTriv
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (S : Finset Pl)
namespace GlobalTheory.Ord2.GwFin
theorem _root_.solution (hL : GlobalTheory.Mem.LiteralAutomorphy.LitCoh) (c : Coef l) (n : ℕ) (V : R2 Ω l)
    (hD : ∀ s i j, mat V s i j ∈ c.O) (hK : ∀ a ∈ (toGS Ω (S : Set Pl)).ker, V a = 1)
    (hc : Continuous V) (hS : ContainsAbove S l) : Finite (Z1 (repS S c n V hD hK)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (Red c 0) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := red_surjective c 0 a
      obtain ⟨y, rfl⟩ := red_surjective c 0 b
      rw [red_eq_iff]
      unfold Cg
      rw [pow_zero, norm_one]
      have hxy : ‖(x : Qbar l) - y‖ ≤ max ‖(x : Qbar l)‖ ‖-(y : Qbar l)‖ := by
        rw [sub_eq_add_neg]; exact IsUltrametricDist.norm_add_le_max _ _
      rw [norm_neg] at hxy
      exact hxy.trans (max_le (norm_le_one c x) (norm_le_one c y))
    infer_instance
  · haveI := (hL.gf ℚ Ω l n (Fin 2 → Red c n) S (repS S c n V hD hK) hn hS
      (contAction_repS S c n V hD hK hc)).2.1
    exact finite_cocycles_of_finite_h1 _
end GlobalTheory.Ord2.GwFin
