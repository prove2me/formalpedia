-- Prove2me | solution 1 for Erdos274.SevenClosure.W_up_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:38:28.187568+00:00
-- url     : https://prove2.me/submissions/d3cd79b8-7966-4a5d-b80f-f40f9f20298c

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Theorems.hex_d6.hex_f6.Thm_Erdos274_ApexCharging_W_up_le


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight ApexCharging
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution (H₀ A : Finset (ι → ℕ)) :
    W r (up (H₀ : Set (ι → ℕ))) ≤ W r (up (A : Set (ι → ℕ))) + W r univ * ∑ h ∈ H₀ \ A, w r h :=
  ApexCharging.W_up_le H₀ A
end Erdos274.SevenClosure
