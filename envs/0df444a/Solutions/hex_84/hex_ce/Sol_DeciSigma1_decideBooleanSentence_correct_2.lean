-- Prove2me | solution 2 for DeciSigma1.decideBooleanSentence_correct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:44:25.212509+00:00
-- url     : https://prove2.me/submissions/03727b44-27c0-4ab5-86bf-5e05e4c692df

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
variable {n : ℕ}
theorem solution (c : Fin n → Bool) (C : Full.Logic.TreeClass)
    (φ : Full.Logic.BooleanSentence n) :
    @decide _ (decideBooleanSentence c C φ) = true ↔ φ.HoldsIn C.Contains c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
