-- Prove2me | solution 2 for GlobalTheory.FinGL.RootExchange.cyc_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:53:35.037713+00:00
-- url     : https://prove2.me/submissions/e744ce6b-f186-4451-baf4-9ee5120f4c76

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
theorem solution (ρ k : ℕ) (h : ρ + k < r) (i : Fin r) : (cyc ρ k h i).val =
    if i.val < ρ then i.val else if i.val < ρ + k then i.val + 1 else if i.val = ρ + k then ρ else i.val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
