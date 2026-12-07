-- Prove2me | solution 2 for DeciSigma1.decideDisjEntailsTopFree_correct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:34.094077+00:00
-- url     : https://prove2.me/submissions/1b7f1ecf-064d-4d5b-a661-766b360ad13e

module
public import Definitions.hex_4f.hex_8a.Def_LeanPool_DeciSigma1_Encodings
public import Definitions.hex_44.hex_7c.Def_LeanPool_DeciSigma1_Holes_Fresh_ElementaryBound
public import Definitions.hex_42.hex_15.Def_LeanPool_DeciSigma1_Holes_Tail_ClosedForm
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_96.hex_0e.Def_LeanPool_DeciSigma1_Main
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1
variable {n : ℕ} {V : Type}
variable [Fintype V] [DecidableEq V] {k : ℕ}
theorem solution (Γ : List (Constraints.TopFree.Lit n V))
    (q : Fin k → V × V) :
    @decide _ (decideDisjEntailsTopFree Γ q) = true ↔ DisjEntailsTopFree Γ q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
