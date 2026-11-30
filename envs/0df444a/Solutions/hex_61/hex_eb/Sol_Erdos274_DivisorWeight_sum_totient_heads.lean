-- Prove2me | solution 1 for Erdos274.DivisorWeight.sum_totient_heads
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:34.407375+00:00
-- url     : https://prove2.me/submissions/b1f36a73-01d4-4c62-b773-458bb648b444

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_f9.hex_74.Thm_Erdos274_GeometricShadow_mem_upSet_heads
public import Theorems.hex_6e.hex_35.Thm_Erdos274_GeometricShadow_upSet_eq_divisorClosure


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
namespace Erdos274.DivisorWeight
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    ∑ e ∈ n.divisors, (if ∃ h ∈ H, h ∣ e then (n / e).totient else 0) =
      divisorMass (H.image (n / ·)) := by
  classical
  have hS : ∀ s ∈ H.image (n / ·), s ∣ n := by
    intro s hs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.div_dvd_of_dvd (hH h hh)
  have h1 : ∑ e ∈ n.divisors, (if ∃ h ∈ H, h ∣ e then (n / e).totient else 0) =
      ∑ d ∈ n.divisors, (if ∃ h ∈ H, h ∣ n / d then d.totient else 0) := by
    rw [← Nat.sum_div_divisors n (fun d ↦ if ∃ h ∈ H, h ∣ n / d then d.totient else 0)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hn]
  rw [h1, ← Finset.sum_filter, divisorMass, mass, ← upSet_eq_divisorClosure hn hS]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  rw [Finset.mem_filter, mem_upSet_heads hn hH, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, h, hh, hhd⟩
    exact ⟨hd, h, hh, by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hd).mp hhd⟩
  · rintro ⟨hd, h, hh, hhd⟩
    exact ⟨⟨hd, hn⟩, h, hh, (Nat.dvd_div_iff_mul_dvd hd).mpr (by rw [mul_comm]; exact hhd)⟩
end Erdos274.DivisorWeight
