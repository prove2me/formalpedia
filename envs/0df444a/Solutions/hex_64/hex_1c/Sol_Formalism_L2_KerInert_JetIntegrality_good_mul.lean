-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:53:18.067497+00:00
-- url     : https://prove2.me/submissions/e3b89259-7390-4f01-b566-313abae2e15a

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_93.hex_06.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_neg
import Theorems.hex_e1.hex_da.Thm_Formalism_L2_KerInert_JetIntegrality_good_of_closed
import Theorems.hex_c4.hex_f4.Thm_Formalism_L2_KerInert_JetIntegrality_good_der
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_dd.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_add
import Theorems.hex_24.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_mul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
variable {p : ℕ} [Fact p.Prime] {σ ι : Type*}
variable (δ : ι → MvPowerSeries σ ℂ_[p] →+ MvPowerSeries σ ℂ_[p])
variable {δ}
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (hmul : ∀ j F G, δ j (F * G) = δ j F * G + F * δ j G)
    {F G : MvPowerSeries σ ℂ_[p]} (hF : Good δ F) (hG : Good δ G) : Good δ (F * G) := by
  let S : AddSubgroup (MvPowerSeries σ ℂ_[p]) :=
    AddSubgroup.closure {H | ∃ F G, Good δ F ∧ Good δ G ∧ H = F * G}
  refine good_of_closed δ (S : Set _) ?_ ?_ _ (AddSubgroup.subset_closure
    (show F * G ∈ {H | ∃ F G, Good δ F ∧ Good δ G ∧ H = F * G} from ⟨F, G, hF, hG, rfl⟩))
  · intro H hH
    induction hH using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨F, G, hF, hG, rfl⟩ := hx
      rw [map_mul]
      exact Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_mul (hF []) (hG [])
    | zero => rw [map_zero]; exact isPadicIntegral_zero
    | add x y _ _ hx hy => rw [map_add]; exact Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_add hx hy
    | neg x _ hx => rw [map_neg]; exact isPadicIntegral_neg hx
  · intro H hH j
    induction hH using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨F, G, hF, hG, rfl⟩ := hx
      rw [hmul]
      exact S.add_mem (AddSubgroup.subset_closure ⟨_, _, good_der δ hF j, hG, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, _, hF, good_der δ hG j, rfl⟩)
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact S.neg_mem hx
end Formalism.L2.KerInert.JetIntegrality
