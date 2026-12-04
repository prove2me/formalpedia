-- Prove2me | solution 1 for Formalism.L2.KerInert.jetsInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:15:56.057097+00:00
-- url     : https://prove2.me/submissions/502078ee-086a-40ab-ae12-0daa2bbf5e60

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_b5.hex_c3.Thm_Formalism_L2_KerInert_JetIntegrality_jets_core
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution : JetsOfInt := by
  intro hInt hOB hME hLD hEU hPJ D cc δ B hcc hδ χ hχ p _ hp5 hinert lam N N' L L' hAdm F hF
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, b, hb, hbo⟩ := hOB D p hp5 hinert N N' L L' hAdm
  obtain ⟨C, wq, hC, hwq⟩ := hME D cc δ hcc hδ p hp5 hinert lam
  have hV := hInt D cc δ B hcc hδ χ hχ p hp5 hinert lam N N' L L' hAdm F hF C wq r b hC hwq hb hbo
  have hC' := hC
  obtain ⟨h1, h2, h3, h4, h6, -⟩ := hC'
  obtain ⟨hl1, hlI⟩ := hLD p hp2 _ wq h1 h2 h3 h4 h6 hwq
  obtain ⟨he1, heJ⟩ := hPJ D cc δ hcc hδ p hp5 hinert lam C wq hC hwq
  exact JetIntegrality.jets_core hp2 lam _ C wq b _ hb F (hEU D cc δ hcc hδ p hp5 hinert lam C hC)
    hl1 hlI he1 heJ hV
end Formalism.L2.KerInert
