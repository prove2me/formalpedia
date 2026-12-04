-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.int_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:39:11.429488+00:00
-- url     : https://prove2.me/submissions/9a5016af-692b-4d43-9a10-960dc09f3c01

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_83.hex_30.Thm_Formalism_L2_KerInert_JetIntegrality_int_of_add
import Theorems.hex_0a.hex_73.Thm_Formalism_L2_KerInert_JetIntegrality_int_of_neg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution {f g : PowerSeries ℂ_[p]} (hf : ∀ n, IsIntP (PowerSeries.coeff n f))
    (hg : ∀ n, IsIntP (PowerSeries.coeff n g)) : ∀ n, IsIntP (PowerSeries.coeff n (f - g)) := by
  rw [sub_eq_add_neg]; exact int_of_add hf (int_of_neg hg)
end Formalism.L2.KerInert.JetIntegrality
