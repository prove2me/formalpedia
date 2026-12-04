-- Prove2me | solution 2 for Formalism.L2.KerInert.JetIntegrality.dl_psubstX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:04:54.551486+00:00
-- url     : https://prove2.me/submissions/adca53cc-276a-4953-b0ba-0fe361a460fd

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_fb.hex_dc.Thm_Formalism_L2_KerInert_JetIntegrality_dX_eq
import Theorems.hex_0b.hex_9f.Thm_Formalism_L2_KerInert_JetIntegrality_dl_apply
import Theorems.hex_8d.hex_c3.Thm_Formalism_L2_KerInert_JetIntegrality_psubstX_mul
import Theorems.hex_ba.hex_98.Thm_Formalism_L2_KerInert_JetIntegrality_psubstX_C
import Theorems.hex_3c.hex_97.Thm_Formalism_L2_KerInert_JetIntegrality_pderiv_psubstX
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
theorem _root_.solution (c : ℂ_[p]) (w h : PowerSeries ℂ_[p]) (i j : Fin r) :
    dl c w j (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) h) =
      if i = j then PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p])
        (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) c * w * dX h) else 0 := by
  rw [dl_apply, pderiv_psubstX]
  split_ifs with hij
  · subst hij; rw [psubstX_mul, psubstX_mul, psubstX_C, dX_eq]
  · rw [mul_zero]
end Formalism.L2.KerInert.JetIntegrality
