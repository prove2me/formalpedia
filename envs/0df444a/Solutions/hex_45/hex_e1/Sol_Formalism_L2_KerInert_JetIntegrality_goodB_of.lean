-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.goodB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:54:27.482498+00:00
-- url     : https://prove2.me/submissions/1b442ca4-d722-40e5-bf15-492faae0c59f

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_55.hex_ba.Thm_Formalism_L2_KerInert_JetIntegrality_cc_subst
import Theorems.hex_43.hex_53.Thm_Formalism_L2_KerInert_JetIntegrality_atLogA_cc
import Theorems.hex_08.hex_a5.Thm_Formalism_L2_KerInert_JetIntegrality_atLog_def
import Theorems.hex_74.hex_ba.Thm_Formalism_L2_KerInert_JetIntegrality_Wd_atLog
import Theorems.hex_2d.hex_6f.Thm_Formalism_FG_FormalGroupCoefficients_cc_subst
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_A_Q1_cc_subst
import Theorems.hex_d0.hex_4a.Thm_Formalism_L2_Th1_A_ZSer_cc_subst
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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p]) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (w : PowerSeries ℂ_[p]) (hw : w * dX (flog (C • wModel lam Λ) wq) = 1)
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])
    (h : Good (dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) w) (atLog D lam Λ C wq b F)) (l : List (Fin r)) :
    IsIntP (MvPowerSeries.constantCoeff (DlB lam b l F)) := by
  have := h l
  rwa [Wd_atLog lam Λ C wq b w hw, atLog_def, cc_subst (atLogA_cc lam Λ C wq b)] at this
end Formalism.L2.KerInert.JetIntegrality
