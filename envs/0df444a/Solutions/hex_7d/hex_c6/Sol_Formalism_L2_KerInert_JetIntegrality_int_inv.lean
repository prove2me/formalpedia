-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.int_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:28:48.467767+00:00
-- url     : https://prove2.me/submissions/f45830c6-b4a0-4f84-a1ab-14bd86eb8bfe

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_12.hex_05.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_one
import Theorems.hex_93.hex_06.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_neg
import Theorems.hex_24.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_mul
import Theorems.hex_1f.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_sum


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
theorem _root_.solution {φ : PowerSeries ℂ_[p]} (h1 : PowerSeries.constantCoeff φ = 1)
    (hφ : ∀ n, IsIntP (PowerSeries.coeff n φ)) : ∀ n, IsIntP (PowerSeries.coeff n φ⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, h1, inv_one]
    split_ifs
    · exact isPadicIntegral_one
    · refine Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_mul (isPadicIntegral_neg isPadicIntegral_one)
        (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_sum _ _ fun x _ => ?_)
      split_ifs with hx
      · exact Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_mul (hφ _) (ih _ hx)
      · exact isPadicIntegral_zero
end Formalism.L2.KerInert.JetIntegrality
