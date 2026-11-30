-- Prove2me | solution 1 for Formalism.L2.Th1.B.law_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T10:49:37.211922+00:00
-- url     : https://prove2.me/submissions/26abc8a1-d6e5-4f22-9dbe-8990b4e0e528

import Mathlib
import Definitions.hex_ab.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementB
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_1a.hex_47.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IntegralInverse
import Definitions.hex_0d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffSeriesAtVariable
import Theorems.hex_b3.hex_80.Thm_Formalism_L2_Th1_B_law_cob_subst
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_2c.hex_59.Thm_Formalism_G_LogP_psubst_injective
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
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
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.G.LogP (hs2 subst2_subst psubst_subst psubst_injective)
variable {K : Type} [NormedField K] {ι : Type}
namespace Formalism.L2.Th1.B
theorem _root_.solution {F : MvPowerSeries (Fin 2) K} {l : PowerSeries K} (h : LawLog F l)
    (U V : MvPowerSeries ι K) (hU : MvPowerSeries.constantCoeff U = 0)
    (hV : MvPowerSeries.constantCoeff V = 0) :
    PowerSeries.subst (MvPowerSeries.subst ![U, V] F) l =
      PowerSeries.subst U l + PowerSeries.subst V l := by
  obtain ⟨hF, -, -, -, hc⟩ := h
  have e := law_cob_subst F hF l U V hU hV
  rw [hc, Formalism.G.LogP.subst_zero' (hs2 hU hV)] at e
  linear_combination -e
end Formalism.L2.Th1.B
