-- Prove2me | solution 1 for Formalism.L2.KerInert.intInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:20:43.295139+00:00
-- url     : https://prove2.me/submissions/8701e7d8-50da-48b2-9898-d3668a15f820

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_7e.hex_f1.Thm_Formalism_L2_KerInert_intS_of_pair
import Theorems.hex_5e.hex_a1.Thm_Formalism_L2_KerInert_transOne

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
theorem _root_.solution (hComb : CombFact) (hPair : PairFact) (hWA : WeakApprox) (hPT : PullTors) (hPull : PullFact)
    (hAlg : AlgFact) (hLin : PSerLin) (hStd : StdStep) (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt) :
    IntInert := by
  unfold IntInert
  intro D cc δ B hcc hδ χ hχ p _ hp hin lam N N' L L' _hA
  unfold IntFirst
  intro F hF
  obtain ⟨m, r, t, L₁, L₁', hr, ht, hL, rfl⟩ := hF
  refine hComb D B.tor p lam N N' L L' m r _ hr (fun k => ?_)
  obtain ⟨hA₁, hE, hE'⟩ := hL k
  exact intS_of_pair hPair hE hE'
    (transOne hComb hPair hWA hPT hPull hAlg hLin hStd hBI hTens hMM B hcc hδ χ hχ p hp hin lam N N' (L₁ k) (L₁' k)
      hA₁ (t k) ((hPair D cc δ p N N' L (L₁ k) L' (L₁' k) hE hE').2 (t k) (ht k)))
end Formalism.L2.KerInert
