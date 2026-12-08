-- Prove2me | solution 3 for GlobalTheory.FinGL.RootExchange.cyc_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:57.654053+00:00
-- url     : https://prove2.me/submissions/8a3fb48e-e380-4e6f-9a0b-352b886aa8c6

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cyc; try unfold val; try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
