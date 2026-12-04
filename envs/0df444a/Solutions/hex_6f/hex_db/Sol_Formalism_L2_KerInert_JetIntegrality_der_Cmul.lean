-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.der_Cmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:56:34.692136+00:00
-- url     : https://prove2.me/submissions/e94facc6-4f17-4618-b6f6-ce30ee8fd6f7

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_C
import Theorems.hex_16.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_mul
import Theorems.hex_65.hex_b0.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_mul
import Theorems.hex_ea.hex_b8.Thm_Formalism_L2_Th1_A_der_mul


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
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (y : Matrix (Fin N') (Fin N) D.host.E) (a : ℂ_[p])
    (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    der D lam y (algebraMap ℂ_[p] _ a * G) = algebraMap ℂ_[p] _ a * der D lam y G := by
  rw [RestC.der_mul, RestC.der_C, mul_zero, add_zero]
end Formalism.L2.KerInert.JetIntegrality
