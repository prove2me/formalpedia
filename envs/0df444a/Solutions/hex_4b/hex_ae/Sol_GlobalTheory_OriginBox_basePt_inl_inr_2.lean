-- Prove2me | solution 2 for GlobalTheory.OriginBox.basePt_inl_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:03:29.229026+00:00
-- url     : https://prove2.me/submissions/42d18a3c-a3bd-4148-bf40-c62936db509d

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingCharacterPhaseOriginValuationLeBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.OriginBox
variable {k : Type} [Field k] {n n' : Type} {c : ℕ}
theorem solution (x₀ : Matrix n n' k) (r : n) (i : Fin (c + 1)) : basePt c x₀ (.inl r) (.inr i) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
