-- Prove2me | solution 1 for GlobalTheory.FlagMoment.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:55:32.679751+00:00
-- url     : https://prove2.me/submissions/aa5b3938-3813-4594-9fba-e6e6e304ef91

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_e9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTriangularFactorUnique
import Definitions.hex_5a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMinorsUnipotentMul
import Definitions.hex_f6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatio
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsNonzeroAeStatement
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionDifferentiableStatement
import Definitions.hex_1e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaJacobianDeterminantStatement
import Definitions.hex_7d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormulaStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangularStatement
import Definitions.hex_83.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetricStatement
import Definitions.hex_e6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeIntegralDensity
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_FlagMoment_exists_unitary
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_90.hex_39.Thm_GlobalTheory_MixDens_NormalCoord_exists_upper_chg_eq_one
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens theta)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMoment
variable {m : ℕ}
namespace GlobalTheory.FlagMoment
theorem _root_.solution {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosDef) (F : Matrix (Fin m) (Fin m) ℂ) :
    ∃ C : ℝ, ∀ x i, ‖diagEntry G F x i‖ ≤ C := by
  obtain ⟨R, -, hR⟩ := MixDens.NormalCoord.exists_upper_chg_eq_one hG
  refine ⟨∑ b, ∑ a, ‖(R⁻¹ * F * R) a b‖, fun x i => ?_⟩
  obtain ⟨u, hu, h⟩ := exists_unitary hG hR x
  have hb (a c) : ‖u a c‖ ≤ 1 := entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 hu) a c
  rw [h, mul_apply]
  refine norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)).trans ?_
  rw [mul_apply]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [norm_mul, conjTranspose_apply, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _ _)
end GlobalTheory.FlagMoment
