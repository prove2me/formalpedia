-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.DlB_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:44.635635+00:00
-- url     : https://prove2.me/submissions/924f477d-b762-4116-95eb-237f8fa9b591

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_a2.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_add
import Theorems.hex_db.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_add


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
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (l : List (Fin r)) (F G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    DlB lam b l (F + G) = DlB lam b l F + DlB lam b l G := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    show der D lam (b j) (DlB lam b l (F + G)) = der D lam (b j) (DlB lam b l F) + der D lam (b j) (DlB lam b l G)
    rw [ih, RestC.der_add]
end Formalism.L2.KerInert.JetIntegrality
