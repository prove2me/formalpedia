-- Prove2me | solution 1 for GlobalTheory.MeanOne.weak_tail_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:52.1496+00:00
-- url     : https://prove2.me/submissions/ab2f4e05-741a-4a5f-a1e5-a5b33fa44c4a

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e9.hex_f7.Thm_GlobalTheory_NefComparisonAlg_abs_tsum_geom_le
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne
open GlobalTheory.NefComparisonAlg
namespace GlobalTheory.MeanOne
theorem _root_.solution {D : D7} (Y : ShimX D.what₂.Tau) (C5 : ℝ) : TailAt Y C5 → TailWeakAt Y C5 := by
  intro h u g hu Qs hQ hdec B
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (h u g hu Qs hQ hdec B)
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2.1
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hlog]
  refine mul_le_mul_of_nonneg_left ?_ hlog
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpk : (1 : ℝ) < (p : ℝ) ^ k := one_lt_pow₀ hp1 (by omega)
  exact abs_tsum_geom_le
    (fun σ : EmbC D => Y.chern (chLie Y.j (k - 1) σ * Qs τ k))
    (fun n => frobEmb D p (n + 1) (Sum.inl τ)) _ _ _ (by positivity) (inv_lt_one_of_one_lt₀ hpk)
end GlobalTheory.MeanOne
