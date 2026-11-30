-- Prove2me | solution 1 for Erdos274.ApexCharging.block_mem_defect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:04.949428+00:00
-- url     : https://prove2.me/submissions/fa153b45-235a-4588-a3ec-a896c73a9276

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up
public import Theorems.hex_11.hex_e5.Thm_Erdos274_ApexCharging_shift_up_isUpperSet
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h : ι → ℕ} (hh : h ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm : m < t) :
    h + Pi.single j 1 + Pi.single i m ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by
  refine ⟨⟨shift_up_isUpperSet _ _ le_self_add hD.1.1, ?_⟩, ?_⟩
  · refine mem_shift_up.2 ⟨h, hh, fun k ↦ ?_⟩
    change h k + (Pi.single j 1 : ι → ℕ) k
      ≤ h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k
    omega
  · intro hz
    obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hz
    have hc : ∀ k, g k + ((Pi.single i t : ι → ℕ) k + (Pi.single j 1 : ι → ℕ) k)
        ≤ h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k := fun k ↦ hle k
    have hgh : g ≤ h := fun k ↦ by
      change g k ≤ h k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    have hne : g ≠ h := by
      rintro rfl
      have := hc i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      omega
    exact hH₀ hg hh hne hgh
end Erdos274.ApexCharging
