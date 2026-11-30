-- Prove2me | solution 1 for GlobalTheory.InverseEntryDifferentiability.prod_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:44.286419+00:00
-- url     : https://prove2.me/submissions/805d67f0-94aa-430b-b3b0-516690ffb5e5

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix
namespace GlobalTheory.InverseEntryDifferentiability
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type} [DecidableEq ι] (h : ι → F → ℂ) (x : F) (s : Finset ι)
    (hh : ∀ i ∈ s, DifferentiableAt ℂ (h i) x) :
    DifferentiableAt ℂ (fun y : F => ∏ i ∈ s, h i y) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hh a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))
end GlobalTheory.InverseEntryDifferentiability
