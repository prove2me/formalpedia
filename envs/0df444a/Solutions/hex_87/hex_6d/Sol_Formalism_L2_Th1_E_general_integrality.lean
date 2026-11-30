-- Prove2me | solution 1 for Formalism.L2.Th1.E.general_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:58:37.611951+00:00
-- url     : https://prove2.me/submissions/acabe4f0-fae3-474c-9283-8635f60cab07

import Definitions.hex_43.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementN
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Theorems.hex_c6.hex_ba.Thm_Formalism_L2_Th1_E_fourth_power
import Theorems.hex_d2.hex_79.Thm_Formalism_L2_Th1_E_GeneralIntOf_of
import Theorems.hex_76.hex_ef.Thm_Formalism_L2_Th1_C_unitaryInv
import Theorems.hex_5c.hex_4f.Thm_Formalism_L2_Th1_E_congruence_iff_simeq
import Theorems.hex_96.hex_35.Thm_Formalism_L2_Th1_E_product_integral
import Theorems.hex_19.hex_26.Thm_Formalism_L2_Th1_E_subst_exp_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (at1 Simeq)
open Formalism.L2.Th1.C (IntMv IntPS IsPt IsLogPair)
open CompatibleChartOperations
open GeneratorMatrix
namespace Formalism.L2.Th1.E
theorem _root_.solution : GeneralIntOf :=
  GeneralIntOf_of fourth_power Formalism.L2.Th1.C.unitaryInv product_integral subst_exp_integral
    congruence_iff_simeq
end Formalism.L2.Th1.E
