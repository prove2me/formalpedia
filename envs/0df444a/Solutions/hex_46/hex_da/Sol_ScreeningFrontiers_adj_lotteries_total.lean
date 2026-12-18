-- Prove2me | solution 1 for ScreeningFrontiers.adj_lotteries_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:32.068985+00:00
-- url     : https://prove2.me/submissions/7650c0ac-8e79-42ae-bf34-289a0e76e044

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

theorem adjlt_int {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (h : X → ℝ)
    (y y' : X) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) :
    ∫ x, h x ∂(pairLottery y y' α) = (1 - α) * h y + α * h y' := by
  unfold pairLottery
  have hi : ∀ z : X, Integrable h (Measure.dirac z) := fun z => integrable_dirac (by simp)
  rw [integral_add_measure ((hi y).smul_measure ENNReal.ofReal_ne_top)
      ((hi y').smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith [hα.2]),
    ENNReal.toReal_ofReal hα.1, smul_eq_mul, smul_eq_mul]

theorem adjlt_lottery {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (Y : Set X)
    (y y' : X) (hy : y ∈ Y) (hy' : y' ∈ Y) (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) :
    IsLotteryOn Y (pairLottery y y' α) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [pairLottery, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by linarith [hα.2]) hα.1]
    simp
  · simp [pairLottery, Measure.dirac_apply, hy, hy']

theorem adjlt_below {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (r : X → X → Prop) (Y : Set X) (z1 z1' z2 z2' : X) (a1 a2 : ℝ)
    (ha1 : a1 ∈ Icc (0:ℝ) 1) (ha2 : a2 ∈ Icc (0:ℝ) 1) (hz1 : z1 ∈ Y) (hz1' : z1' ∈ Y)
    (hz2 : z2 ∈ Y) (hz2' : z2' ∈ Y) (hr1 : r z1 z1') (hr2 : r z2 z2') (h12 : r z1' z2) :
    stLE r Y (pairLottery z1 z1' a1) (pairLottery z2 z2' a2) := by
  intro h _ _ hmon
  rw [adjlt_int h z1 z1' a1 ha1, adjlt_int h z2 z2' a2 ha2]
  have e1 := hmon z1 hz1 z1' hz1' hr1
  have e2 := hmon z1' hz1' z2 hz2 h12
  have e3 := hmon z2 hz2 z2' hz2' hr2
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1.2) (sub_nonneg.mpr e1),
    mul_nonneg ha2.1 (sub_nonneg.mpr e3)]

theorem adjlt_same {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (r : X → X → Prop) (Y : Set X) (z z' : X) (a1 a2 : ℝ)
    (ha1 : a1 ∈ Icc (0:ℝ) 1) (ha2 : a2 ∈ Icc (0:ℝ) 1) (hz : z ∈ Y) (hz' : z' ∈ Y)
    (hr : r z z') (h12 : a1 ≤ a2) :
    stLE r Y (pairLottery z z' a1) (pairLottery z z' a2) := by
  intro h _ _ hmon
  rw [adjlt_int h z z' a1 ha1, adjlt_int h z z' a2 ha2]
  have e1 := hmon z hz z' hz' hr
  nlinarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr e1)]

theorem solution {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (r : X → X → Prop) (Y : Set X)
    (hr : IsTotalOn r Y) :
    (∀ a ∈ adjLotteries r Y, IsLotteryOn Y a) ∧
      ∀ a ∈ adjLotteries r Y, ∀ b ∈ adjLotteries r Y, stLE r Y a b ∨ stLE r Y b a := by
  obtain ⟨hrefl, -, -, htot⟩ := hr
  refine ⟨?_, ?_⟩
  · rintro a ⟨y, y', α, ⟨hy, hy', -, -⟩, hα, rfl⟩
    exact adjlt_lottery Y y y' hy hy' α hα
  · rintro a ⟨y1, y1', α, ⟨h1, h1', hr1, hadj1⟩, hα, rfl⟩ b
      ⟨y2, y2', β, ⟨h2, h2', hr2, hadj2⟩, hβ, rfl⟩
    by_cases c1 : r y1' y2
    · exact Or.inl (adjlt_below r Y y1 y1' y2 y2' α β hα hβ h1 h1' h2 h2' hr1 hr2 c1)
    by_cases c2 : r y2' y1
    · exact Or.inr (adjlt_below r Y y2 y2' y1 y1' β α hβ hα h2 h2' h1 h1' hr2 hr1 c2)
    have d1 : r y2 y1' := (htot y1' h1' y2 h2).resolve_left c1
    have d2 : r y1 y2' := (htot y2' h2' y1 h1).resolve_left c2
    have n1 : y2 ≠ y1' := fun e => c1 (by rw [← e]; exact hrefl y2 h2)
    have n2 : y1 ≠ y2' := fun e => c2 (by rw [← e]; exact hrefl y1 h1)
    have eq1 : y1 = y2 := by
      rcases htot y1 h1 y2 h2 with h | h
      · rcases hadj1 y2 h2 h d1 with e | e
        · exact e.symm
        · exact absurd e n1
      · rcases hadj2 y1 h1 h d2 with e | e
        · exact e
        · exact absurd e n2
    subst eq1
    have eq2 : y1' = y2' := by
      rcases htot y1' h1' y2' h2' with h | h
      · rcases hadj2 y1' h1' hr1 h with e | e
        · exact absurd e.symm n1
        · exact e
      · rcases hadj1 y2' h2' hr2 h with e | e
        · exact absurd e.symm n2
        · exact e.symm
    subst eq2
    rcases le_total α β with h | h
    · exact Or.inl (adjlt_same r Y y1 y1' α β hα hβ h1 h1' hr1 h)
    · exact Or.inr (adjlt_same r Y y1 y1' β α hβ hα h1 h1' hr1 h)
