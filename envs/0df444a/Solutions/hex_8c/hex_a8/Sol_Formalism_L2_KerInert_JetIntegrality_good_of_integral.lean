-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.good_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:20:05.365098+00:00
-- url     : https://prove2.me/submissions/c0aa90fd-e645-4eda-9df8-d25780743087

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_e1.hex_da.Thm_Formalism_L2_KerInert_JetIntegrality_good_of_closed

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
variable {p : ℕ} [Fact p.Prime] {σ ι : Type*}
variable (δ : ι → MvPowerSeries σ ℂ_[p] →+ MvPowerSeries σ ℂ_[p])
variable {δ}
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (hint : ∀ j G, IntegralMv G → IntegralMv (δ j G)) {G : MvPowerSeries σ ℂ_[p]}
    (hG : IntegralMv G) : Good δ G := by
  refine good_of_closed δ {G | IntegralMv G} ?_ (fun G hG j => hint j G hG) G hG
  intro G hG
  have := hG 0
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this
end Formalism.L2.KerInert.JetIntegrality
