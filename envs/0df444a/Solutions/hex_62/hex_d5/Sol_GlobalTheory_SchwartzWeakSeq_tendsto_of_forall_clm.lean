-- Prove2me | solution 1 for GlobalTheory.SchwartzWeakSeq.tendsto_of_forall_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:09.323015+00:00
-- url     : https://prove2.me/submissions/025ebfca-c1ed-48ae-b431-0124656cc2ba

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto
import Theorems.hex_50.hex_72.Thm_GlobalTheory_SchwInt_iterEvalCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SchwInt.iterEvalCLM_apply



set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq
namespace GlobalTheory.SchwartzWeakSeq
theorem _root_.solution {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] {a : ℕ → G} {a₀ : G}
    (h : ∀ φ : G →L[ℂ] ℂ, Tendsto (fun j => φ (a j)) atTop (𝓝 (φ a₀))) :
    Tendsto a atTop (𝓝 a₀) := by
  let e := (Module.finBasis ℂ G).equivFunL
  have he : Tendsto (fun j => e (a j)) atTop (𝓝 (e a₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    exact h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have h3 := (e.symm.continuous.tendsto _).comp he
  simpa [Function.comp_def] using h3
end GlobalTheory.SchwartzWeakSeq
