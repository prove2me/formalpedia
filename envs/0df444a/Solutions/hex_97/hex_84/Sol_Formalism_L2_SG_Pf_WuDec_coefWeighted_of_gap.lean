-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.coefWeighted_of_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:23.293855+00:00
-- url     : https://prove2.me/submissions/27521634-4963-4224-addf-374c8af117d4

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Theorems.hex_ab.hex_b4.Thm_Formalism_L2_SG_Pf_WuDec_gapBig_of_gapHyp
import Theorems.hex_66.hex_a0.Thm_Formalism_L2_SG_Pf_WuDec_coefW_cast
import Theorems.hex_77.hex_03.Thm_Formalism_L2_SG_Pf_WuDec_eps_cast
import Theorems.hex_17.hex_f4.Thm_Formalism_L2_SG_Pf_WuDec_lam_cast
import Theorems.hex_f2.hex_52.Thm_Formalism_L2_SG_Pf_WuDec_first_count_le_log
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_12.hex_85.Thm_Formalism_L2_SG_WuDecayPf_one_le_opn
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_S_Inh_obj_isHCParam_lamSH
import Theorems.hex_09.hex_8b.Thm_Formalism_MainNotions_lambda_highest_weight_eq
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution (hC : CoefWeightedLoc) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) :
    CoefWeighted X := by
  intro v
  have hl : Formalism.QuantumDeterminants.IsHCParam (Formalism.MainNotions.CayleySignature.lam48 D.R.k D.R.rS (Formalism.MainNotions.v48 D (X.pl v)) (Formalism.MainNotions.b48 D (X.pl v))) := by
    rw [Formalism.MainNotions.lambda_highest_weight_eq]; exact Formalism.MainNotions.S.Inh.obj_isHCParam_lamSH D.R (D.hc (X.pl v))
  have key := coefW_cast hC hl (gapBig_of_gapHyp D hG (X.pl v)) (hdim X) (X.B.I.ε v) (X.B.lam v)
    (eps_cast X v) (lam_cast X v) (X.B.σ v) (X.ds v) (X.B.w v) (X.low v)
  have hn : 0 < X.B.I.n := by rw [hdim X]; omega
  refine lt_of_le_of_lt (lintegral_mono fun g => ?_) key
  show ‖coefV X v g‖ₑ * _ ≤ _
  gcongr
  all_goals first | exact one_le_opn hn g | exact first_count_le_log X
end Formalism.L2.SG.Pf.WuDec
