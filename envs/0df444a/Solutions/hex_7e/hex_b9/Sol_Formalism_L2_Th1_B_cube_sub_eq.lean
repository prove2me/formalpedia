-- Prove2me | solution 1 for Formalism.L2.Th1.B.cube_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T10:20:26.032027+00:00
-- url     : https://prove2.me/submissions/24f71891-aa94-4906-a217-ab075f6cde63

import Mathlib
import Definitions.hex_ab.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementB
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_6e.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffEqZeroOfParallelogram
import Theorems.hex_d3.hex_6a.Thm_Formalism_L2_Th1_B_constantCoeff_subst_one_variable
import Theorems.hex_79.hex_c7.Thm_Formalism_L2_Th1_B_cube_log_inv
import Theorems.hex_27.hex_4c.Thm_Formalism_L2_Th1_B_cube_add_eq
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_2c.hex_59.Thm_Formalism_G_LogP_psubst_injective
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
import Theorems.hex_08.hex_fc.Thm_Formalism_InvariantFactorPaths_G7_equivalence_rules
import Theorems.hex_19.hex_1f.Thm_P2M_Formalism_G_LogP_subst_zero__b4a287294211


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 in3 swap2 DivAB equivalence_rules)
open Formalism.G.LogP (hs2 subst2_subst psubst_subst psubst_injective subst_zero')
variable {K : Type} [NormedField K] [CharZero K] {ι : Type}
namespace Formalism.L2.Th1.B
theorem _root_.solution {F : MvPowerSeries (Fin 2) K} {l i : PowerSeries K} (h : LawLog F l)
    (hi : IsInv l i) (U V W : MvPowerSeries ι K) (hU : MvPowerSeries.constantCoeff U = 0)
    (hV : MvPowerSeries.constantCoeff V = 0) (hW : MvPowerSeries.constantCoeff W = 0)
    (e : PowerSeries.subst U l - PowerSeries.subst V l = PowerSeries.subst W l) :
    MvPowerSeries.subst ![U, PowerSeries.subst V i] F = W :=
  cube_add_eq h U _ W hU (constantCoeff_subst_one_variable i hi.1 V hV) hW (by rw [cube_log_inv hi V hV, ← e]; ring)
end Formalism.L2.Th1.B
