-- Prove2me | solution 1 for Erdos274.Step4Closure.shift_add_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:14.491265+00:00
-- url     : https://prove2.me/submissions/233b6125-4745-43b6-93c0-207d7584aa14

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {ι κ α : Type*} [Fintype ι]
omit [Fintype ι]
namespace Erdos274.Step4Closure
theorem _root_.solution (H : Set (ι → ℕ)) (e f : ι → ℕ) :
    shift (e + f) (up H) ⊆ shift f (up H) ∩ shift e (up H) := by
  intro z hz
  obtain ⟨h, hh, hle⟩ := mem_shift_up.1 hz
  refine ⟨mem_shift_up.2 ⟨h, hh, le_trans ?_ hle⟩, mem_shift_up.2 ⟨h, hh, le_trans ?_ hle⟩⟩
  · exact add_le_add le_rfl le_add_self
  · exact add_le_add le_rfl le_self_add
end Erdos274.Step4Closure
