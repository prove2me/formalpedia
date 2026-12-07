-- Prove2me | solution 2 for BalanceSpecification.mem_avoidingLanguage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:04.545568+00:00
-- url     : https://prove2.me/submissions/c0e5a825-8656-48b0-864b-156991b3c431

module
public import Definitions.hex_ba.hex_e2.Def_BalanceSpecificaton_Counting
public import Definitions.hex_28.hex_11.Def_BalanceSpecificaton_Growth
public import Mathlib.Tactic
public import Definitions.hex_c6.hex_05.Def_BalanceSpecificaton_Occurrence
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open Filter
open scoped Topology
variable {A : Type*} [Fintype A] {L : Set (Word A)}
omit [Fintype A]
theorem solution {v w : Word A} :
    w ∈ avoidingLanguage L v ↔ w ∈ L ∧ ¬v <:+: w := by 
  exact Iff.rfl
