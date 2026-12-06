-- Prove2me | solution 1 for ssc_tm_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:04.878596+00:00
-- url     : https://prove2.me/submissions/e00f4ac1-b914-4c0f-b3ad-e22c2787676e

import Definitions.hex_df.hex_f8.Def_SscStackWorkflow
import Theorems.hex_3d.hex_3d.Thm_ssc_tm_stack_execute

open Ssc Ssc.StackCode Ssc.StackCode.Workflow

/-- One fixed one-tape machine links a finite family of stack routines. Stage times add;
their largest simultaneous working storage bounds the tape independently of the number of calls. -/
theorem solution {k : ℕ} {I : Type} [Fintype I] (parts : I→Routine (k+1))
    (route : I→Route (k+1) I) (start : I) :
    ∃ (q : ℕ) (M : Machine q), ∀ (w : List Symbol) (B T : ℕ) (out : Banks (k+1)),
      Symbol.blank∉w → Execution parts route B start (initialBanks k w) T out →
      ∃ t≤3*w.length*(w.length+1)+8*w.length+3*k+8+8*(B+1)*T,
        HaltsUsing M w (fun bits=>bits=out 0) t (2*w.length+B+3) := by
  classical
  refine ⟨_,compile (table parts route) (enter parts (some start)),?_⟩
  intro w B T out clean tr
  exact ssc_tm_stack_execute (table parts route) (enter parts (some start)) none w out clean rfl tr.run
