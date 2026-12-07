-- Prove2me | solution 2 for DeciSigma1.decideDisjEntails_correct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:27:11.268734+00:00
-- url     : https://prove2.me/submissions/da721997-c331-4703-9f41-9a4f1053c23d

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
variable {n k : ℕ} {V : Type}
variable [Fintype V] [DecidableEq V]
theorem solution (c : Fin n → Bool) (Γ : List (Constraints.LitT n V))
    (q : Fin k → V × V) : @decide _ (decideDisjEntails c Γ q) = true ↔ DisjEntails c Γ q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
