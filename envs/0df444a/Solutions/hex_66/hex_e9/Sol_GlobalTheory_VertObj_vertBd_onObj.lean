-- Prove2me | solution 1 for GlobalTheory.VertObj.vertBd_onObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:37:56.201492+00:00
-- url     : https://prove2.me/submissions/477a6f35-a686-4695-8d0f-7c1a2e7e8f5f

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormPullbackDegreeStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_9a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreTwistExistsStatement
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Definitions.hex_d6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLogBoundPrimeWeightsStatement
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetricStatement
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPowerStatement
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverAntitoneCombStatement
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Theorems.hex_4f.hex_bb.Thm_GlobalTheory_VertObj_log_div_pred_nonneg
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_VertObj_sum_diff_le
import Theorems.hex_52.hex_a1.Thm_GlobalTheory_VertObj_top_sub_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_f3.Thm_GlobalTheory_InterpChgSmooth_smooth_phR
import Theorems.hex_0e.hex_36.Thm_GlobalTheory_Mean4O_fR_sub_eq_top_sub
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
noncomputable section
open GlobalTheory GlobalTheory.VertObj
namespace GlobalTheory.VertObj
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ _ T _ _ => VertBd T := by
  intro h1 h2 D O hc hf A T H h
  obtain ⟨C, hC⟩ := top_sub_le h1 h2 D O hc hf A T H h
  have hsm := GlobalTheory.InterpChgSmooth.smooth_phR h1 h2 D O hc hf A T H h
  refine ⟨max C 0 * (1 + 3 / Real.log 2), fun B hB c u hu hn s hs R hR => ?_⟩
  have hR2 : 2 ≤ R := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [fR_sub_eq_top_sub D O.Y T B 2 c u s R fun σ => hsm c u σ R hR2]
  have h3 := hC B hB c u hu hn s hs
  have hS := sum_diff_le D O.Y B hB
  have hS0 := Finset.sum_nonneg fun p (_ : p ∈ GlobalTheory.FlagAr.setB O.Y B \ GlobalTheory.FlagAr.setB O.Y 2) =>
    log_div_pred_nonneg p
  calc _ ≤ C * _ := h3
    _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    _ ≤ max C 0 * ((1 + 3 / Real.log 2) * Real.log B) := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
    _ = _ := by ring
end GlobalTheory.VertObj
