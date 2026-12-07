-- Prove2me | solution 2 for GlobalTheory.SliceTwo.toUnits_blkK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:57:46.434107+00:00
-- url     : https://prove2.me/submissions/0bc93372-f9e1-4f9f-b60b-57ba062bbd26

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
omit [NumberField E] [IsTotallyComplex E]
theorem solution (hr : r ≤ a) (k : Kinf E (a - r)) :
    Unitary.toUnits (blkK hr k) = blkGL hr (1, Unitary.toUnits k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
