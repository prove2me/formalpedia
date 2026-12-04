-- Prove2me | solution 1 for Formalism.L2.KerInert.pullback_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:08.090948+00:00
-- url     : https://prove2.me/submissions/60db4dc4-9114-4479-aebf-8215a2a5fe84

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_50.hex_63.Thm_Formalism_L2_KerInert_PullbackComparison_pSer_comp
import Theorems.hex_a5.hex_48.Thm_Formalism_L2_KerInert_PullbackComparison_emb_mem
import Theorems.hex_40.hex_bd.Thm_Formalism_L2_KerInert_PullbackComparison_tPullL_apply
import Theorems.hex_ca.hex_1e.Thm_Formalism_L2_KerInert_PullbackComparison_tPull_entry_mem
import Theorems.hex_29.hex_1f.Thm_Formalism_L2_KerInert_PullbackComparison_tPull_embV
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_KerInert_PullbackComparison_U_pull
import Theorems.hex_0a.hex_b8.Thm_Formalism_L2_KerInert_PullbackComparison_lamC_sum_mul
import Theorems.hex_9d.hex_a8.Thm_Formalism_L2_KerInert_PullbackComparison_cz_apply
import Theorems.hex_ce.hex_02.Thm_Formalism_L2_KerInert_PullbackComparison_locBasis_pull
import Theorems.hex_27.hex_a0.Thm_Formalism_L2_KerInert_PullbackComparison_ortho_pull
import Theorems.hex_c8.hex_d8.Thm_Formalism_L2_KerInert_PullbackComparison_atLog_subst
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical PullbackComparison
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.KerInert
theorem _root_.solution : PullFact := by
  intro D cc δ p _ lam N N' γ γ' M M' t G hAlg hInt
  unfold IntS at hInt ⊢
  intro C wq r b hC hwq hb hon
  have h1 : (γ : Matrix (Fin N) (Fin N) D.host.E) * star (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 γ.2
  have h2 : star (γ : Matrix (Fin N) (Fin N) D.host.E) * (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 γ.2
  have h3 : (γ' : Matrix (Fin N') (Fin N') D.host.E) * star (γ' : Matrix (Fin N') (Fin N') D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 γ'.2
  have h4 : star (γ' : Matrix (Fin N') (Fin N') D.host.E) * (γ' : Matrix (Fin N') (Fin N') D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 γ'.2
  have hc : ∀ (s : D.what₂.Tau × Fin N' × Fin N) (i : Fin r),
      ∑ k, lamC lam (cz D (tPullL cc δ (γ : Matrix (Fin N) (Fin N) D.host.E)
        (γ' : Matrix (Fin N') (Fin N') D.host.E) (coordV D k)) s) * lamC lam (embT D k.1 (b i k.2.1 k.2.2)) =
      lamC lam (embT D s.1 ((star (γ' : Matrix (Fin N') (Fin N') D.host.E) * b i *
        (γ : Matrix (Fin N) (Fin N) D.host.E)) s.2.1 s.2.2)) := by
    intro s i
    rw [← lamC_sum_mul lam Finset.univ _ _ (fun k => tPull_entry_mem cc δ _ _ s k) (fun k => emb_mem D _ _)]
    congr 1
    have := cz_apply (tPullL cc δ (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E))
      (embV D (tor0 D cc δ) (b i)) s
    rw [tPullL_apply, tPull_embV] at this
    exact this.symm
  rw [U_pull cc δ _ _ h1 h3 t G,
    pSer_comp D _ hAlg.1 hAlg.2 (tPullL cc δ (γ : Matrix (Fin N) (Fin N) D.host.E)
      (γ' : Matrix (Fin N') (Fin N') D.host.E)) (fun s k => tPull_entry_mem cc δ _ _ s k) lam,
    atLog_subst lam _ C wq b (fun i => star (γ' : Matrix (Fin N') (Fin N') D.host.E) * b i *
      (γ : Matrix (Fin N) (Fin N) D.host.E)) _ hc]
  exact hInt C wq r _ hC hwq (locBasis_pull p _ _ h1 h2 h3 h4 M M' b hb) (ortho_pull _ _ h1 h3 b hon)
end Formalism.L2.KerInert
