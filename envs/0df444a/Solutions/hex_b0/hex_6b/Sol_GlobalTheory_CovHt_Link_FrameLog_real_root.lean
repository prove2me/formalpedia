-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.FrameLog.real_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:50:59.840316+00:00
-- url     : https://prove2.me/submissions/cd1bdcf5-74cf-4f35-b072-8ec4f4c36a75

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
namespace GlobalTheory.CovHt.Link.FrameLog
theorem _root_.solution {p a b V r : ℝ} {nM nQ q τ rn : ℕ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hV : 0 < V)
    (hM : 0 < nM) (hQ : 0 < nQ) (hq : 0 < q) (hr : r * q = rn)
    (h : p ^ (nM * (nQ * q)) = a ^ (nQ * q) * b ^ (nM * τ * rn) * V) :
    p = a ^ (1 / (nM : ℝ)) * (b ^ (1 / (nQ : ℝ))) ^ ((τ : ℝ) * r) * Real.exp (Real.log V / ((nM * (nQ * q) : ℕ) : ℝ)) := by
  have hK : nM * (nQ * q) ≠ 0 := by positivity
  have hM' : (nM : ℝ) ≠ 0 := by positivity
  have hQ' : (nQ : ℝ) ≠ 0 := by positivity
  have hK' : ((nM * (nQ * q) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  refine (pow_left_inj₀ hp (by positivity) hK).1 ?_
  have e1 : (a ^ (1 / (nM : ℝ))) ^ (nM * (nQ * q)) = a ^ (nQ * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have e2 : ((b ^ (1 / (nQ : ℝ))) ^ ((τ : ℝ) * r)) ^ (nM * (nQ * q)) = b ^ (nM * τ * rn) := by
    rw [← Real.rpow_mul hb, ← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]
    congr 1
    push_cast
    rw [← hr]
    field_simp
  have e3 : Real.exp (Real.log V / ((nM * (nQ * q) : ℕ) : ℝ)) ^ (nM * (nQ * q)) = V := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hK', Real.exp_log hV]
  rw [h, mul_pow, mul_pow, e1, e2, e3]
end GlobalTheory.CovHt.Link.FrameLog
