-- Prove2me | solution 1 for Kyprianou.Ch02.prmFiniteWindowDiracLawV2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T06:21:14.096846+00:00
-- url     : https://prove2.me/submissions/906daf73-c1bf-402b-827e-225e7194b8d7

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_5a.hex_be.Def_LevyStochCalc_Probability_IntegerValuedMeasure_F000
import Theorems.hex_8c.hex_74.Thm_Kyprianou_Ch02_finiteRegionPRMFiniteSupportAllNaturalWindowsV1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hfinite : ν B < ⊤) :
    ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ s : Finset (ℝ × ℝ),
      (N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) =
        ∑ p ∈ s, ((N.N ω).restrict (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B)) {p} • Measure.dirac p := by
  classical
  filter_upwards
    [Kyprianou.Ch02.finiteRegionPRMFiniteSupportAllNaturalWindowsV1 P ν N B hB hfinite]
    with ω hω
  intro T
  obtain ⟨s, hs⟩ := hω T
  refine ⟨s, ?_⟩
  set W : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B with hW
  set μ : Measure (ℝ × ℝ) := N.N ω with hμ
  ext A hA
  rw [Measure.restrict_apply hA, MeasureTheory.Measure.finsetSum_apply]
  -- The mass of `A ∩ W` is the sum of the point masses in `s ∩ A ∩ W`,
  -- since the part of the window outside `s` is null.
  have h0 : μ ((A ∩ W) \ (s : Set (ℝ × ℝ))) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left Set.inter_subset_right) hs
  have hsplit : μ (A ∩ W) = μ ((A ∩ W) ∩ (s : Set (ℝ × ℝ))) := by
    have h := measure_sdiff_add_inter (μ := μ) (A ∩ W) (Finset.measurableSet s)
    rw [h0, zero_add] at h
    exact h.symm
  have hset : (A ∩ W) ∩ (s : Set (ℝ × ℝ)) = ↑(s.filter (fun p => p ∈ A ∩ W)) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    tauto
  have key : μ (A ∩ W) = ∑ p ∈ s.filter (fun p => p ∈ A ∩ W), μ {p} := by
    rw [hsplit, hset, ← MeasureTheory.sum_measure_singleton]
  -- Each Dirac term contributes its point mass exactly on `A ∩ W`.
  have hterm : ∀ p : ℝ × ℝ,
      ((μ.restrict W) {p} • Measure.dirac p) A =
        if p ∈ A ∩ W then μ {p} else 0 := by
    intro p
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    simp only [Set.indicator_apply, Pi.one_apply]
    by_cases hpA : p ∈ A
    · rw [if_pos hpA, mul_one]
      by_cases hpW : p ∈ W
      · rw [if_pos ⟨hpA, hpW⟩, Measure.restrict_apply (measurableSet_singleton p)]
        have hcap : ({p} : Set (ℝ × ℝ)) ∩ W = {p} :=
          Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hpW)
        rw [hcap]
      · rw [if_neg (fun h => hpW h.2), Measure.restrict_apply (measurableSet_singleton p)]
        have hcap : ({p} : Set (ℝ × ℝ)) ∩ W = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨rfl, hxW⟩
          exact hpW hxW
        rw [hcap, measure_empty]
    · rw [if_neg hpA, mul_zero, if_neg (fun h => hpA h.1)]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_filter]
  exact key
