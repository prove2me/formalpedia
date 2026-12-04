-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.goodB_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:05.197581+00:00
-- url     : https://prove2.me/submissions/1cfceea7-9b5a-4040-b9e3-e540cb97238d

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_97.hex_50.Thm_Formalism_L2_KerInert_JetIntegrality_DlB_add
import Theorems.hex_a7.hex_c8.Thm_Formalism_L2_KerInert_JetIntegrality_DlB_zero
import Theorems.hex_9d.hex_02.Thm_Formalism_L2_KerInert_JetIntegrality_DlB_Cmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_add
import Theorems.hex_24.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_mul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → ℂ_[p]) (ha : ∀ i, IsIntP (a i))
    (G : ι → MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (hG : ∀ i, GoodB lam b (G i)) :
    GoodB lam b (∑ i ∈ s, algebraMap ℂ_[p] _ (a i) * G i) := by
  refine Finset.sum_induction _ (GoodB lam b) (fun F G hF hG l => ?_) (fun l => ?_) (fun i _ l => ?_)
  · rw [DlB_add, map_add]; exact RestC.isPadicIntegral_add (hF l) (hG l)
  · rw [DlB_zero, map_zero]; exact isPadicIntegral_zero
  · rw [DlB_Cmul, map_mul]
    have e : MvPowerSeries.constantCoeff (algebraMap ℂ_[p] (MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (a i))
        = a i := by
      rfl
    rw [e]
    exact RestC.isPadicIntegral_mul (ha i) (hG i l)
end Formalism.L2.KerInert.JetIntegrality
