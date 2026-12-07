-- Prove2me | solution 2 for GlobalTheory.WeilM.ugFst_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:57.833468+00:00
-- url     : https://prove2.me/submissions/e350e0d7-7076-4721-b330-e1430defd8e0

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Kronecker
open GlobalTheory GlobalTheory.WeilM
variable {R : Type} [CommRing R]
variable {α β κ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
theorem solution {J : Matrix β β (R × R)} (h : UG (swapA R) J) :
    (ugFst J h).val = cmp₁ ((h : GL β (R × R)) : Matrix β β (R × R)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
