-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.int_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:59.008503+00:00
-- url     : https://prove2.me/submissions/d432742c-565c-4167-93f7-3655ffb6815e

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_12.hex_05.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_one
import Theorems.hex_9c.hex_1f.Thm_Formalism_L2_KerInert_JetIntegrality_int_of_mul
import Theorems.hex_56.hex_ea.Thm_Formalism_L2_Th1_C_USideB_int_of_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
theorem _root_.solution {f : PowerSeries ℂ_[p]} (hf : ∀ n, IsIntP (PowerSeries.coeff n f)) (k : ℕ) :
    ∀ n, IsIntP (PowerSeries.coeff n (f ^ k)) := by
  induction k with
  | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs; exacts [isPadicIntegral_one, isPadicIntegral_zero]
  | succ k ih => rw [pow_succ]; exact int_of_mul ih hf
end Formalism.L2.KerInert.JetIntegrality
