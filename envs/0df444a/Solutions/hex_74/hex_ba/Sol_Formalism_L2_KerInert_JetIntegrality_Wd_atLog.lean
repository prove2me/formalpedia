-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.Wd_atLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:08.483593+00:00
-- url     : https://prove2.me/submissions/38fd480c-9467-4182-982f-9ef3dcb72e2c

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_88.hex_17.Thm_Formalism_L2_KerInert_JetIntegrality_atLog_der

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
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p]) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (w : PowerSeries ℂ_[p]) (hw : w * dX (flog (C • wModel lam Λ) wq) = 1) (l : List (Fin r))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    Wd (dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) w) l (atLog D lam Λ C wq b F) = atLog D lam Λ C wq b (DlB lam b l F) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    show dl _ w j (Wd _ l _) = atLog D lam Λ C wq b (der D lam (b j) (DlB lam b l F))
    rw [ih, atLog_der lam Λ C wq b w hw]
end Formalism.L2.KerInert.JetIntegrality
