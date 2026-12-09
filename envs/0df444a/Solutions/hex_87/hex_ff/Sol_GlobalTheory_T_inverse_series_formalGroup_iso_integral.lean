-- Prove2me | solution 1 for GlobalTheory.T.inverse_series_formalGroup_iso_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:39.353233+00:00
-- url     : https://prove2.me/submissions/c0ea812c-0522-4af0-be06-b90aa3377ffa

import Mathlib
import Definitions.hex_c4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegral
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InverseSeriesFormalGroupIsoIntegralStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_a3.hex_51.Thm_GlobalTheory_InverseSeriesIntegral_v_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (g : Formalism.MainNotions.GL3Theta.G1 l), g.Ok → ∀ (hLT : Formalism.L2.G.Pend.LTIso g) (n : ℕ), ‖PowerSeries.coeff n (Formalism.L2.KerInert.BeCob.vLT hLT)‖ ≤ 1 := by
  first | exact @GlobalTheory.InverseSeriesIntegral.v_integral | exact GlobalTheory.InverseSeriesIntegral.v_integral | (intros; apply GlobalTheory.InverseSeriesIntegral.v_integral <;> assumption)
end _root_.GlobalTheory.T
