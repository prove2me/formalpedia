-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.cc_psubstX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:50:44.503874+00:00
-- url     : https://prove2.me/submissions/361f6ee1-959f-4756-80b4-1d81aeab6efb

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_55.hex_ba.Thm_Formalism_L2_KerInert_JetIntegrality_cc_subst
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1a.hex_ed.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst
import Theorems.hex_c3.hex_7e.Thm_Formalism_L2_Th1_C_USideB_cc_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution {r : ℕ} (i : Fin r) (f : PowerSeries ℂ_[p]) :
    MvPowerSeries.constantCoeff (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) f) =
      PowerSeries.constantCoeff f := by
  rw [PowerSeries.subst_def, cc_subst (fun _ => MvPowerSeries.constantCoeff_X i)]
  rfl
end Formalism.L2.KerInert.JetIntegrality
