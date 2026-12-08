-- Prove2me | solution 2 for GlobalTheory.ValMax.val_int_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:50.054701+00:00
-- url     : https://prove2.me/submissions/2bcfb464-0760-4ed7-8ec2-19d5ebb60f8b

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ValMax
variable {Ω : Type} [Field Ω]
theorem solution (V : ValuationSubring Ω) (z : ℤ) : V.valuation (z : Ω) ≤ 1 := by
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
