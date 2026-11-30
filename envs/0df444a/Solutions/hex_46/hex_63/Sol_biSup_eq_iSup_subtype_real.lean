-- Prove2me | solution 1 for biSup_eq_iSup_subtype_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:51.548463+00:00
-- url     : https://prove2.me/submissions/b19ee197-81dd-40f3-8a66-2b934d0d91bc

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
omit [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {f : A → ℝ}
    (hne : s.Nonempty) (hzero : ∃ t ∈ s, f t = 0) :
    ⨆ t ∈ s, f t = ⨆ (t : ↥s), f t.1 := by
  haveI : Nonempty ↥s := hne.to_subtype
  haveI : Nonempty A := ⟨hne.some⟩
  obtain ⟨t₀, ht₀, hft₀⟩ := hzero

  -- Check if bounded above
  by_cases hbdd : BddAbove (f '' s)
  · -- Bounded case: use the conditional lemmas
    have hbdd_subtype : BddAbove (range (fun (u : ↥s) => f u.1)) := by
      obtain ⟨M, hM⟩ := hbdd
      use M
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact hM ⟨u, hu, rfl⟩
    have hbdd_biSup : BddAbove (range (fun t => ⨆ (_ : t ∈ s), f t)) := by
      obtain ⟨M, hM⟩ := hbdd
      use max M 0
      rintro _ ⟨t, rfl⟩
      by_cases ht' : t ∈ s
      · simp only [ciSup_pos ht']
        exact le_max_of_le_left (hM ⟨t, ht', rfl⟩)
      · simp only
        rw [ciSup_neg ht', Real.sSup_empty]
        exact le_max_right M 0
    apply le_antisymm
    · apply ciSup_le
      intro t
      by_cases ht : t ∈ s
      · simp only [ciSup_pos ht]
        exact le_ciSup hbdd_subtype ⟨t, ht⟩
      · rw [ciSup_neg ht, Real.sSup_empty]
        calc (0 : ℝ) = f t₀ := hft₀.symm
          _ ≤ ⨆ (t : ↥s), f t.1 := le_ciSup hbdd_subtype ⟨t₀, ht₀⟩
    · apply ciSup_le
      intro ⟨t, ht⟩
      have h : f t = ⨆ (_ : t ∈ s), f t := by simp [ht]
      rw [h]
      exact le_ciSup hbdd_biSup t

  · -- Unbounded case: both sides are 0 for ℝ
    have hbdd_subtype : ¬ BddAbove (range (fun (u : ↥s) => f u.1)) := by
      intro ⟨M, hM⟩
      apply hbdd
      use M
      rintro _ ⟨t, ht, rfl⟩
      exact hM ⟨⟨t, ht⟩, rfl⟩
    have hbdd_biSup : ¬ BddAbove (range (fun t => ⨆ (_ : t ∈ s), f t)) := by
      intro ⟨M, hM⟩
      apply hbdd
      use M
      rintro _ ⟨t, ht, rfl⟩
      have := hM ⟨t, rfl⟩
      simp only [ciSup_pos ht] at this
      exact this
    rw [Real.iSup_of_not_bddAbove hbdd_biSup]
    rw [Real.iSup_of_not_bddAbove hbdd_subtype]
