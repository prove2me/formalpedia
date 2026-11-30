-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_objective_least_index_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:57:09.950137+00:00
-- url     : https://prove2.me/submissions/218c509c-202d-4076-bbae-7d747ef67a3a

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_0a.hex_a3.Thm_FoundationsML_ModelSelection_rademacher_complexity_mono_binary

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (h : X → ℝ) (k : ℕ) (hk : 1 ≤ k) (hh : h ∈ Hk k) :
    EmpiricalError S c h + RademacherComplexity D (Hk (LeastIndex Hk h)) m +
        Real.sqrt (Real.log (LeastIndex Hk h) / m) ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m) := by
  have hchain : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Hk a ⊆ Hk b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hNested n (le_trans ha hn))
  have hspec : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
    Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) ⟨k, hk, hh⟩
  have hle : LeastIndex Hk h ≤ k := Nat.sInf_le ⟨hk, hh⟩
  have hsub := hchain _ _ hspec.1 hle
  have hR := FoundationsML.ModelSelection.rademacher_complexity_mono_binary D m _ _ hsub
    ⟨h, hspec.2⟩ (hHk k hk) (hHk_sup _ hspec.1) (hHk_sup k hk)
  have hS : Real.sqrt (Real.log (LeastIndex Hk h) / m) ≤ Real.sqrt (Real.log k / m) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (by exact_mod_cast hspec.1)
    exact_mod_cast hle
  linarith
