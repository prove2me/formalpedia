-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.psubstX_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:55:11.542809+00:00
-- url     : https://prove2.me/submissions/4525acbf-eef3-4cc5-884c-21917d7e189a

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_63.hex_4b.Thm_Formalism_L2_KerInert_JetIntegrality_hsX
import Theorems.hex_9e.hex_37.Thm_Formalism_ELL_FormalGroupCubeJets_hsX
import Theorems.hex_b4.hex_23.Thm_Formalism_FG_FormalGroupCoefficients_hsX
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (i : Fin r) (c : ℂ_[p]) :
    PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) c) =
      algebraMap ℂ_[p] (MvPowerSeries (Fin r) ℂ_[p]) c := by
  rw [← PowerSeries.coe_substAlgHom (hsX i), AlgHom.commutes]
end Formalism.L2.KerInert.JetIntegrality
