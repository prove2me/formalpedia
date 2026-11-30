-- Prove2me | solution 1 for Erdos274.GeometricShadow.upSet_eq_divisorClosure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:33.952098+00:00
-- url     : https://prove2.me/submissions/f02f26a1-97ca-49e7-973c-c313cd453b87

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Theorems.hex_1f.hex_87.Thm_Erdos274_GeometricShadow_mem_upSet
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset
namespace Erdos274.GeometricShadow
theorem _root_.solution {r : ℕ} {S : Finset ℕ} (hr : r ≠ 0)
    (hS : ∀ s ∈ S, s ∣ r) : upSet r S = divisorClosure S := by
  ext d
  simp only [mem_upSet, divisorClosure, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, s, hsS, hds⟩
    refine ⟨s, hsS, Nat.mem_divisors.mpr ⟨hds, ?_⟩⟩
    rintro rfl
    exact hr (Nat.eq_zero_of_zero_dvd (hS 0 hsS))
  · rintro ⟨s, hsS, hd⟩
    rw [Nat.mem_divisors] at hd
    exact ⟨Nat.mem_divisors.mpr ⟨hd.1.trans (hS s hsS), hr⟩, s, hsS, hd.1⟩
end Erdos274.GeometricShadow
