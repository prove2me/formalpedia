-- Prove2me | solution 1 for Erdos274.ApexCharging.mem_shift_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:40:54.247128+00:00
-- url     : https://prove2.me/submissions/7999906e-265c-4f4b-9067-116a35783860

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_0d.hex_13.Thm_Erdos274_ExpWeight_mem_shift
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
namespace Erdos274.ApexCharging
theorem _root_.solution {e z : ι → ℕ} {H : Set (ι → ℕ)} :
    z ∈ shift e (up H) ↔ ∃ h ∈ H, h + e ≤ z := by
  rw [mem_shift]
  constructor
  · rintro ⟨hez, h, hH, hle⟩
    refine ⟨h, hH, fun k ↦ ?_⟩
    have h1 := hez k
    have h2 := hle k
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    omega
  · rintro ⟨h, hH, hle⟩
    refine ⟨fun k ↦ ?_, h, hH, fun k ↦ ?_⟩ <;>
    · have h1 := hle k
      simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
      omega
end Erdos274.ApexCharging
