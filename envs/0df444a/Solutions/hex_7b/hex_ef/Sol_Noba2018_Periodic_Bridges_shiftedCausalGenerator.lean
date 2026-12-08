-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.shiftedCausalGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:50.478691+00:00
-- url     : https://prove2.me/submissions/92221d09-4784-417d-bdb9-9c70d77ee869

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_73.hex_68.Thm_Noba2018_Periodic_Bridges_discountedGeneratorZeroPast
import Theorems.hex_3d.hex_38.Thm_Noba2018_Periodic_Bridges_discountedGeneratorTranslation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (U A : ℝ → ℝ)
    (hZero : ∀ t ≤ 0, U t = 0)
    (h1 : deriv U 0 = 0)
    (h2 : L.σ = 0 ∨ iteratedDeriv 2 U 0 = 0)
    (hPositive : ∀ t > 0, L.GeneratorIntegrable U t ∧ discountedGenerator L q U t = A t)
    (x : ℝ) :
    let F (z : ℝ) := U (z-b)
    L.GeneratorIntegrable F x ∧ discountedGenerator L q F x = if x ≤ b then 0 else A (x-b) := by
  dsimp only
  let F (z : ℝ) := U (z-b)
  have he : x-b+b=x := sub_add_cancel x b
  have H := Noba2018.Periodic.Bridges.discountedGeneratorTranslation L U q b (x-b)
  change (L.GeneratorIntegrable F (x-b+b) ↔ L.GeneratorIntegrable U (x-b)) ∧
    discountedGenerator L q F (x-b+b) = discountedGenerator L q U (x-b) at H
  rw [he] at H
  change L.GeneratorIntegrable F x ∧ discountedGenerator L q F x = if x ≤ b then 0 else A (x-b)
  by_cases h : x ≤ b
  · rw [if_pos h]
    have ht : x-b ≤ 0 := sub_nonpos.mpr h
    have hu : ∀ y ≤ x-b, U y = 0 := fun _ hy => hZero _ (hy.trans ht)
    rcases ht.lt_or_eq with ht | ht
    · have hU : U =ᶠ[𝓝 (x-b)] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds ht] with y hy
        exact hZero _ (le_of_lt (show y < 0 from hy))
      have hd : deriv U (x-b) = 0 := by
        rw [hU.deriv_eq]
        exact deriv_const _ _
      have hd2 : iteratedDeriv 2 U (x-b) = 0 := by
        rw [hU.iteratedDeriv_eq]
        simp
      obtain ⟨hi,hG⟩ := Noba2018.Periodic.Bridges.discountedGeneratorZeroPast
        L q (x-b) U hu hd (Or.inr hd2)
      exact ⟨H.1.mpr hi,H.2.trans hG⟩
    · obtain ⟨hi,hG⟩ := Noba2018.Periodic.Bridges.discountedGeneratorZeroPast
        L q (x-b) U hu (by simpa only [ht] using h1) (by simpa only [ht] using h2)
      exact ⟨H.1.mpr hi,H.2.trans hG⟩
  · rw [if_neg h]
    obtain ⟨hi,hG⟩ := hPositive _ (sub_pos.mpr (lt_of_not_ge h))
    exact ⟨H.1.mpr hi,H.2.trans hG⟩
