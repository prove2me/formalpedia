-- Prove2me | solution 1 for GlobalTheory.T.log_ratio_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:31:30.714875+00:00
-- url     : https://prove2.me/submissions/fed20b7d-6e3e-48f8-aa44-70bb3cb7b349

import Mathlib
import Definitions.hex_5f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRatioLowerBound
import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_10.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRatioLowerBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_93.hex_d9.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_lower
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_WeightAlgebra_ScalB_lower
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b5.hex_36.Thm_GlobalTheory_CovTop_MeasLow_lower
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_DegreeGrowth_lower
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_27.hex_44.Thm_GlobalTheory_LiftsToDetOne_lower
import Theorems.hex_73.hex_48.Thm_GlobalTheory_LiftsToSymplectic_lower
import Theorems.hex_63.hex_b6.Thm_GlobalTheory_Mem_Base_KsExact_lower
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_VolFin_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → Closed FamHyp fun Fm _ => ∃ K : ℝ, 0 ≤ K ∧ EvTied Fm fun _ _ _ p => ∀ i, -(K * unitE p) ≤ Real.log (ratAt p i) := by
  first | exact @GlobalTheory.CovTop.MeasLow.lower | exact GlobalTheory.CovTop.MeasLow.lower | (intros; apply GlobalTheory.CovTop.MeasLow.lower <;> assumption)
end _root_.GlobalTheory.T
