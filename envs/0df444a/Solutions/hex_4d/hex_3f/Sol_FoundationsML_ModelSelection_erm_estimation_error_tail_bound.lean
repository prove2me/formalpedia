-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_estimation_error_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:54:37.519134+00:00
-- url     : https://prove2.me/submissions/74206f57-28f5-459f-9807-93024b3f1ec9

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_73.hex_93.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_two_sided_pointwise
import Theorems.hex_88.hex_0e.Thm_FoundationsML_ModelSelection_erm_excess_le_two_sup_deviation

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (erm : (Fin m → X) → (X → ℝ)) (herm_mem : ∀ S, erm S ∈ H)
    (herm_min : ∀ S, ∀ h ∈ H, EmpiricalError S c (erm S) ≤ EmpiricalError S c h)
    (ε : ℝ) (hε : 2 * RademacherComplexity D H m < ε) :
    (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        ε < GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H)}).toReal ≤
      2 * Real.exp (-2 * m * (ε / 2 - RademacherComplexity D H m) ^ 2) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set Rm := RademacherComplexity D H m
  set t := ε / 2 - Rm with ht
  have htpos : 0 < t := by linarith
  set δ := 2 * Real.exp (-2 * m * t ^ 2) with hδ
  have hδpos : 0 < δ := by positivity
  show μ.real _ ≤ δ
  rcases le_or_gt 1 δ with h1 | h1
  · exact le_trans measureReal_le_one h1
  have hs : Real.sqrt (Real.log (2 / δ) / (2 * m)) = t := by
    have : 2 / δ = Real.exp (2 * m * t ^ 2) := by
      rw [hδ, show -2 * (m : ℝ) * t ^ 2 = -(2 * m * t ^ 2) by ring, Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [show 2 * (m : ℝ) * t ^ 2 / (2 * m) = t ^ 2 by field_simp]
    exact Real.sqrt_sq htpos.le
  obtain ⟨MG, PG⟩ := binary_uniform_deviation_two_sided_pointwise D c hc hc_meas H hHne hH hH_meas
    H0 hH0c hH0s hH0d m hm δ hδpos h1
  rw [hs] at MG PG
  set G := {S : Fin m → X | ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤ Rm + t}
  have hsub : {S : Fin m → X |
      ε < GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H)} ⊆ Gᶜ := by
    intro S hS hG
    simp only [Set.mem_ofPred_eq] at hS
    have hG' : ∀ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| ≤ Rm + t := hG
    obtain ⟨h0, hh0⟩ := hHne
    have ha : 0 ≤ Rm + t := le_trans (abs_nonneg _) (hG' h0 hh0)
    have hsup : (⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h|) ≤ Rm + t :=
      Real.iSup_le (fun h => Real.iSup_le (fun hh => hG' h hh) ha) ha
    have key := erm_excess_le_two_sup_deviation D c H ⟨h0, hh0⟩ m S (erm S) (herm_mem S)
      (herm_min S)
    have : 2 * (Rm + t) = ε := by rw [ht]; ring
    linarith
  calc μ.real {S : Fin m → X |
        ε < GeneralizationError D c (erm S) - sInf (GeneralizationError D c '' H)}
      ≤ μ.real Gᶜ := measureReal_mono hsub
    _ = 1 - μ.real G := probReal_compl_eq_one_sub MG
    _ ≤ δ := by
      have : 1 - δ ≤ μ.real G := PG
      linarith
