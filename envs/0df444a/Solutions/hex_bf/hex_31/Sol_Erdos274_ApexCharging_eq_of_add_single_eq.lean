-- Prove2me | solution 1 for Erdos274.ApexCharging.eq_of_add_single_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:32.7398+00:00
-- url     : https://prove2.me/submissions/52430a7a-e618-4c37-92f2-fc5c80ea7c15

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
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
    {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀) {m m' : ℕ}
    (heq : h + Pi.single i m = h' + Pi.single i m') : h = h' ∧ m = m' := by
  have hc : ∀ k, h k + (Pi.single i m : ι → ℕ) k = h' k + (Pi.single i m' : ι → ℕ) k :=
    fun k ↦ by simpa only [Pi.add_apply] using congrFun heq k
  have hci : h i + m = h' i + m' := by simpa using hc i
  rcases le_total m m' with hmm | hmm
  · have hle : h' ≤ h := fun k ↦ by
      change h' k ≤ h k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    by_cases hne : h' = h
    · subst hne; exact ⟨rfl, by omega⟩
    · exact absurd hle (hH₀ hh' hh hne)
  · have hle : h ≤ h' := fun k ↦ by
      change h k ≤ h' k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    by_cases hne : h = h'
    · subst hne; exact ⟨rfl, by omega⟩
    · exact absurd hle (hH₀ hh hh' hne)
end Erdos274.ApexCharging
