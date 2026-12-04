-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.term_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:58.964791+00:00
-- url     : https://prove2.me/submissions/4110038d-e79e-4a07-a195-8a2ac8209924

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_a3.hex_1d.Thm_Formalism_L2_KerInert_JetIntegrality_coeff_smul_Xpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_mul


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
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution {a : ℂ_[p]} (ha : IsIntP a) {k n : ℕ} (hk : 1 ≤ k) {P : PowerSeries ℂ_[p]}
    (hP : ∀ i < n, IsIntP (PowerSeries.coeff i P)) :
    IsIntP (PowerSeries.coeff n (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a * PowerSeries.X ^ k * P)) := by
  rw [coeff_smul_Xpow]
  split_ifs with h
  · exact RestC.isPadicIntegral_mul ha (hP _ (by omega))
  · exact isPadicIntegral_zero
end Formalism.L2.KerInert.JetIntegrality
