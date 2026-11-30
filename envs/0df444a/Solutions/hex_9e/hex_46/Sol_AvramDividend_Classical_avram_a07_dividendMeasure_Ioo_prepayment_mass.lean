-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_dividendMeasure_Ioo_prepayment_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:19:04.824414+00:00
-- url     : https://prove2.me/submissions/876a18fa-6189-472f-ae84-cfef609a854a

import Mathlib.MeasureTheory.Measure.Stieltjes
import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_28.hex_a3.Thm_AvramDividend_Classical_dividendMeasure_Ioc_lt_top
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

/-- The final stopped mesh cell excludes the dividend atom at the stop.
Its mass is the prepayment dividend less the initial right limit. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s t : ℝ≥0) (hst : s < t) :
    (dividendMeasure D ω (Ioo (s : ℝ) (t : ℝ))).toReal =
      D t ω - rightLimit D s ω := by
  let μ := dividendMeasure D ω
  have hst' : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hst
  have heq : Ioo (s : ℝ) (t : ℝ) ∪ {(t : ℝ)} = Ioc (s : ℝ) (t : ℝ) := by
    ext y
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro (h | rfl)
      · exact ⟨h.1, h.2.le⟩
      · exact ⟨hst', le_rfl⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with ht | ht
      · exact Or.inl ⟨h.1, ht⟩
      · exact Or.inr ht
  have hdis : Disjoint (Ioo (s : ℝ) (t : ℝ)) {(t : ℝ)} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hadd : μ (Ioo (s : ℝ) (t : ℝ)) + μ {(t : ℝ)} =
      μ (Ioc (s : ℝ) (t : ℝ)) := by
    rw [← measure_union hdis (measurableSet_singleton (t : ℝ)), heq]
  have hfinite : μ (Ioc (s : ℝ) (t : ℝ)) < ⊤ :=
    dividendMeasure_Ioc_lt_top D hD ω (s : ℝ) (t : ℝ)
  have h₁ : μ (Ioo (s : ℝ) (t : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite.ne (measure_mono Ioo_subset_Ioc_self)
  have h₂ : μ {(t : ℝ)} ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfinite.ne
    apply measure_mono
    intro y hy
    have hy' : y = (t : ℝ) := by simpa using hy
    subst y
    exact ⟨hst', le_rfl⟩
  have hnon₁ : 0 ≤ rightLimit D t ω - rightLimit D s ω :=
    sub_nonneg.mpr
      (avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω hst.le)
  have hnon₂ : 0 ≤ rightLimit D t ω - D t ω :=
    sub_nonneg.mpr (dividendStrategy_le_rightLimit D hD ω t)
  have h := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add h₁ h₂] at h
  change (dividendMeasure D ω (Ioo (s : ℝ) (t : ℝ))).toReal +
    (dividendMeasure D ω {(t : ℝ)}).toReal =
    (dividendMeasure D ω (Ioc (s : ℝ) (t : ℝ))).toReal at h
  rw [dividendMeasure_singleton_eq_rightLimit_sub D hD,
    dividendMeasure_Ioc_rightLimit D hD, ENNReal.toReal_ofReal hnon₁,
    ENNReal.toReal_ofReal hnon₂] at h
  linarith
