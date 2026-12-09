-- Prove2me | solution 1 for Kyprianou.Ch02.finiteRegionPoissonIntegralLocalFiniteStepV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:28:11.762454+00:00
-- url     : https://prove2.me/submissions/450c9644-9bf8-4023-af34-61ad241277aa

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hSupport : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ s : Finset (ℝ × ℝ),
      N.N ω ((Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ))) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ T : ℝ≥0, t < T ∧
      ∃ (s : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ),
        ∀ u : ℝ≥0, u < T →
          (∫ z in (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B),
            z.2 ∂(N.N ω)) =
            ∑ p ∈ s, if p.1 ≤ (u : ℝ) then w p else 0 := by
  classical
  -- The reference intensity of a natural window is `T * ν B < ⊤`, so `N` is
  -- a.s. `ℕ`-valued on every natural window (one common event over `T : ℕ`).
  -- This finiteness is load-bearing: `hSupport` alone does not bound the
  -- point masses, and an infinite atom with nonzero mark would make the
  -- Bochner integral junk (`0`) while the finite sum is nonzero.
  have hRef : ∀ T : ℕ,
      LevyStochCalc.Poisson.referenceIntensity ν
        (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) ≠ ⊤ := by
    intro T
    unfold LevyStochCalc.Poisson.referenceIntensity
    rw [MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.restrict_apply measurableSet_Ioc]
    have hInter : Set.Ioc (0 : ℝ) (T : ℝ) ∩ Set.Ici (0 : ℝ)
        = Set.Ioc (0 : ℝ) (T : ℝ) := by
      apply Set.inter_eq_left.mpr
      intro x hx
      exact Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioc.mp hx).1)
    rw [hInter, Real.volume_Ioc]
    simp only [sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  have hIntAll : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ n : ℕ,
      N.N ω (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ B) = n := by
    rw [MeasureTheory.ae_all_iff]
    intro T
    exact N.integer_valued (measurableSet_Ioc.prod hB) (hRef T)
  filter_upwards [hSupport, hIntAll] with ω hSupp hInt
  intro t
  obtain ⟨s, hs⟩ := hSupp (⌈(t : ℝ)⌉₊ + 1)
  obtain ⟨m, hm⟩ := hInt (⌈(t : ℝ)⌉₊ + 1)
  refine ⟨((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0), ?_, s,
    fun p => if p ∈ Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B
      then (N.N ω {p}).toReal * p.2 else 0, ?_⟩
  · have htT : (t : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    exact_mod_cast htT
  · intro u hu
    have hun : (u : ℝ) < ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hu
    have hAsub : Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B ⊆
        Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B := by
      intro x hx
      rw [Set.mem_prod, Set.mem_Ioc] at hx ⊢
      exact ⟨⟨hx.1.1, le_trans hx.1.2 hun.le⟩, hx.2⟩
    have hnull : N.N ω ((Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ))) = 0 := by
      apply MeasureTheory.measure_mono_null _ hs
      intro x hx
      rw [Set.mem_diff] at hx ⊢
      exact ⟨hAsub hx.1, hx.2⟩
    -- Every point mass inside the window is finite, since the window's total
    -- mass is the natural number `m`.
    have hfin : ∀ p ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B, N.N ω {p} < ⊤ := by
      intro p hp
      calc N.N ω {p}
          ≤ N.N ω (Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B) :=
            MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr (hAsub hp))
        _ = (m : ℝ≥0∞) := hm
        _ < ⊤ := ENNReal.natCast_lt_top m
    -- The window agrees with the finite set `s.filter (· ∈ window)` a.e.
    have hEq : (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) =ᵐ[N.N ω]
        ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ)) := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · have hdiff : (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) \
            ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) : Finset (ℝ × ℝ)) :
              Set (ℝ × ℝ)) =
            (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) \ (s : Set (ℝ × ℝ)) := by
          ext x
          simp only [Set.mem_diff, Finset.mem_coe, Finset.mem_filter]
          tauto
        rw [hdiff]
        exact hnull
      · have hempty : ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) :
              Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) \
            Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro x hx
          exact hx.2 (Finset.mem_filter.mp (Finset.mem_coe.mp hx.1)).2
        rw [hempty]
        exact MeasureTheory.measure_empty
    -- The marked coordinate is integrable on the finite support set.
    have hIntOn : IntegrableOn (fun z : ℝ × ℝ => z.2)
        ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) : Finset (ℝ × ℝ)) :
          Set (ℝ × ℝ)) (N.N ω) := by
      have hU : ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) :
          Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
          ⋃ p ∈ ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) :
            Finset (ℝ × ℝ)) : Set (ℝ × ℝ)), {p} :=
        (Set.biUnion_of_singleton _).symm
      rw [hU, MeasureTheory.integrableOn_finite_biUnion (Finset.finite_toSet _)]
      intro p hp
      exact MeasureTheory.integrableOn_singleton
        (hx := hfin p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
    calc (∫ z in Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B, z.2 ∂(N.N ω))
        = ∫ z in ((s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B) :
              Finset (ℝ × ℝ)) : Set (ℝ × ℝ)), z.2 ∂(N.N ω) :=
          MeasureTheory.setIntegral_congr_set hEq
      _ = ∑ p ∈ s.filter (· ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B),
            (N.N ω).real {p} • p.2 :=
          MeasureTheory.setIntegral_finset _ hIntOn
      _ = ∑ p ∈ s, if p ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B
            then (N.N ω {p}).toReal * p.2 else 0 := by
          rw [Finset.sum_filter]
          simp only [MeasureTheory.measureReal_def, smul_eq_mul]
      _ = ∑ p ∈ s, if p.1 ≤ (u : ℝ) then
            (if p ∈ Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B
              then (N.N ω {p}).toReal * p.2 else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hle : p.1 ≤ (u : ℝ)
          · by_cases hmem : 0 < p.1 ∧ p.2 ∈ B
            · have hA : p ∈ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B :=
                Set.mem_prod.mpr ⟨Set.mem_Ioc.mpr ⟨hmem.1, hle⟩, hmem.2⟩
              have hW : p ∈ Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B :=
                Set.mem_prod.mpr
                  ⟨Set.mem_Ioc.mpr ⟨hmem.1, le_trans hle hun.le⟩, hmem.2⟩
              simp only [hA, hW, hle, if_true]
            · have hA : p ∉ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B := by
                intro hp
                rw [Set.mem_prod, Set.mem_Ioc] at hp
                exact hmem ⟨hp.1.1, hp.2⟩
              have hW : p ∉ Set.Ioc (0 : ℝ) ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ) ×ˢ B := by
                intro hp
                rw [Set.mem_prod, Set.mem_Ioc] at hp
                exact hmem ⟨hp.1.1, hp.2⟩
              simp only [hA, hW, hle, if_true, if_false]
          · have hA : p ∉ Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ B := by
              intro hp
              rw [Set.mem_prod, Set.mem_Ioc] at hp
              exact hle hp.1.2
            simp only [hA, hle, if_false]
