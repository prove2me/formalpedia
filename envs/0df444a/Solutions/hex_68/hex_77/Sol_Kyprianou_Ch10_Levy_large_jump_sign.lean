-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.large_jump_sign
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:58:26.728613+00:00
-- url     : https://prove2.me/submissions/be13648e-1a34-49e4-aa79-e8b6b4f898b7

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
import Theorems.hex_b3.hex_e9.Thm_Kyprianou_Ch10_Levy_no_neg_atoms_ae
import Theorems.hex_c9.hex_99.Thm_LevyStochCalc_Poisson_ae_isIntegerValued_restrict_kls
import Theorems.hex_db.hex_4a.Thm_Kyprianou_Ch02_integerValuedFiniteDiracV1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Set.Iio 0) = 0)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => Kyprianou.largeJumpProcess P ν N t ω) := by
  classical
  -- The large-jump window at time t.
  set W : ℝ≥0 → Set (ℝ × ℝ) :=
    fun t => Set.Ioc 0 (t : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|} with hWdef
  have hWmeas : ∀ t : ℝ≥0, MeasurableSet (W t) := by
    intro t
    show MeasurableSet (Set.Ioc 0 (t : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|})
    exact measurableSet_Ioc.prod
      (measurableSet_le measurable_const continuous_abs.measurable)
  -- Finite intensity of every window.
  have hWfin : ∀ t : ℝ≥0,
      LevyStochCalc.Poisson.referenceIntensity ν (W t) ≠ ⊤ := by
    intro t
    show LevyStochCalc.Poisson.referenceIntensity ν
        (Set.Ioc 0 (t : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) ≠ ⊤
    unfold LevyStochCalc.Poisson.referenceIntensity
    rw [Measure.prod_prod]
    apply ne_of_lt
    apply ENNReal.mul_lt_top
    · rw [Measure.restrict_apply measurableSet_Ioc]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    · exact hν.measure_setOf_abs_ge_lt_top one_pos
  -- Good set: D1 (no negative marks) + integer-valued restricts at rational times.
  have hD1 := Kyprianou.Ch10.Levy.no_neg_atoms_ae hν hneg N
  have hInt : ∀ q : ℚ≥0, ∀ᵐ ω ∂P,
      LevyStochCalc.Probability.IsIntegerValued ((N.N ω).restrict (W (q : ℝ≥0))) :=
    fun q => LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls N (hWmeas _) (hWfin _)
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ≥0,
      LevyStochCalc.Probability.IsIntegerValued ((N.N ω).restrict (W (q : ℝ≥0))) :=
    MeasureTheory.ae_all_iff.mpr hInt
  filter_upwards [hD1, hall] with ω hD1ω hIntω
  intro s t hst
  -- A rational time above t.
  obtain ⟨q, hq⟩ := exists_rat_gt (t : ℝ)
  have hq0 : (0 : ℚ) ≤ q := by
    have h : (0 : ℝ) ≤ (q : ℝ) := le_trans (by positivity) (le_of_lt hq)
    exact_mod_cast h
  set Q : ℚ≥0 := ⟨q, hq0⟩ with hQdef
  have hQeq : ((Q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
  have hQt : (t : ℝ) ≤ ((Q : ℝ≥0) : ℝ) := hQeq.symm ▸ le_of_lt hq
  have hQs : (s : ℝ) ≤ ((Q : ℝ≥0) : ℝ) :=
    le_trans (by exact_mod_cast hst) hQt
  -- The Dirac representation on the rational window.
  obtain ⟨s₀, hs₀⟩ := Kyprianou.Ch02.integerValuedFiniteDiracV1
    ((N.N ω).restrict (W (Q : ℝ≥0))) (hIntω Q)
  -- Mass of each atom is finite.
  have hcfin : ∀ a : ℝ × ℝ,
      ((N.N ω).restrict (W (Q : ℝ≥0))) {a} ≠ ⊤ := by
    intro a
    obtain ⟨n, hn⟩ := hIntω Q Set.univ MeasurableSet.univ
    have hle : ((N.N ω).restrict (W (Q : ℝ≥0))) {a}
        ≤ ((N.N ω).restrict (W (Q : ℝ≥0))) Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [hn] at hle
    exact ne_of_lt (lt_of_le_of_lt hle (ENNReal.natCast_lt_top n))
  -- Atoms with positive mass lie in the window and have nonnegative mark.
  have hmass : ∀ a : ℝ × ℝ,
      ((N.N ω).restrict (W (Q : ℝ≥0))) {a} ≠ 0 → a ∈ W (Q : ℝ≥0) ∧ 0 ≤ a.2 := by
    intro a hca
    have hmem : a ∈ W (Q : ℝ≥0) := by
      by_contra hna
      apply hca
      have hempty : ({a} : Set (ℝ × ℝ)) ∩ W (Q : ℝ≥0) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [Set.mem_singleton_iff] at hx1
        exact hna (hx1 ▸ hx2)
      rw [Measure.restrict_apply (measurableSet_singleton a), hempty, measure_empty]
    refine ⟨hmem, ?_⟩
    by_contra hlt
    push_neg at hlt
    apply hca
    have hsub : ({a} : Set (ℝ × ℝ)) ∩ W (Q : ℝ≥0)
        ⊆ Set.Ioc 0 ((Q : ℝ≥0) : ℝ) ×ˢ Set.Iio (0 : ℝ) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      rw [Set.mem_singleton_iff] at hx1
      subst x
      have hx2' : a.1 ∈ Set.Ioc 0 ((Q : ℝ≥0) : ℝ) ∧ 1 ≤ |a.2| := hx2
      exact ⟨hx2'.1, hlt⟩
    have h0 := hD1ω (Q : ℝ≥0)
    have hle : (N.N ω) (({a} : Set (ℝ × ℝ)) ∩ W (Q : ℝ≥0))
        ≤ (N.N ω) (Set.Ioc 0 ((Q : ℝ≥0) : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
      measure_mono hsub
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    exact le_antisymm (hle.trans_eq h0) bot_le
  -- The integral over a window is the finite atom sum.
  have hformula : ∀ u : ℝ≥0, (u : ℝ) ≤ ((Q : ℝ≥0) : ℝ) →
      Kyprianou.largeJumpProcess P ν N u ω
        = ∑ a ∈ s₀, (if a ∈ W u then
            (((N.N ω).restrict (W (Q : ℝ≥0))) {a}).toReal * a.2 else 0) := by
    intro u hu
    have hWsub : W u ⊆ W (Q : ℝ≥0) :=
      Set.prod_mono (Set.Ioc_subset_Ioc_right hu) (Set.Subset.refl _)
    have hstep1 : (∫ z in W u, z.2 ∂(N.N ω))
        = ∫ z in W u, z.2 ∂((N.N ω).restrict (W (Q : ℝ≥0))) := by
      rw [show (N.N ω).restrict (W u)
          = ((N.N ω).restrict (W (Q : ℝ≥0))).restrict (W u) from
        (Measure.restrict_restrict_of_subset hWsub).symm]
    have hdirac : ∀ a : ℝ × ℝ, (Measure.dirac a).restrict (W u)
        = if a ∈ W u then Measure.dirac a else 0 := by
      intro a
      by_cases ha : a ∈ W u
      · rw [if_pos ha]
        apply MeasureTheory.Measure.ext
        intro t ht
        rw [Measure.restrict_apply ht, MeasureTheory.Measure.dirac_apply,
          MeasureTheory.Measure.dirac_apply]
        by_cases hat : a ∈ t
        · have hmem : a ∈ t ∩ W u := ⟨hat, ha⟩
          have h1 : (t ∩ W u).indicator (1 : ℝ × ℝ → ℝ≥0∞) a = (1 : ℝ × ℝ → ℝ≥0∞) a :=
            Set.indicator_of_mem hmem 1
          have h2 : t.indicator (1 : ℝ × ℝ → ℝ≥0∞) a = (1 : ℝ × ℝ → ℝ≥0∞) a :=
            Set.indicator_of_mem hat 1
          exact h1.trans h2.symm
        · have hnot : a ∉ t ∩ W u := fun h => hat h.1
          have h1 : (t ∩ W u).indicator (1 : ℝ × ℝ → ℝ≥0∞) a = 0 :=
            Set.indicator_of_notMem hnot 1
          have h2 : t.indicator (1 : ℝ × ℝ → ℝ≥0∞) a = 0 := Set.indicator_of_notMem hat 1
          exact h1.trans h2.symm
      · rw [if_neg ha, Measure.restrict_eq_zero, MeasureTheory.Measure.dirac_apply,
          Set.indicator_of_notMem ha]
    have hdist : (∑ a ∈ s₀, ((N.N ω).restrict (W (Q : ℝ≥0))) {a} • Measure.dirac a).restrict (W u)
        = ∑ a ∈ s₀, ((N.N ω).restrict (W (Q : ℝ≥0))) {a} • (Measure.dirac a).restrict (W u) := by
      clear hs₀
      induction s₀ using Finset.induction with
      | empty => simp
      | insert a s₀ ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add,
          Measure.restrict_smul, ih]
    have hintg : ∀ a ∈ s₀, Integrable (fun z : ℝ × ℝ => z.2)
        (((N.N ω).restrict (W (Q : ℝ≥0))) {a} • (Measure.dirac a).restrict (W u)) := by
      intro a _
      rw [hdirac a]
      by_cases ha : a ∈ W u
      · rw [if_pos ha]
        exact (MeasureTheory.integrable_dirac (by simp)).smul_measure (hcfin a)
      · rw [if_neg ha, smul_zero]
        exact integrable_zero_measure
    unfold Kyprianou.largeJumpProcess
    rw [hstep1]
    conv_lhs => rw [hs₀]
    show (∫ z, z.2 ∂((∑ a ∈ s₀, ((N.N ω).restrict (W (Q : ℝ≥0))) {a} • Measure.dirac a).restrict (W u))) = _
    rw [hdist, MeasureTheory.integral_finsetSum_measure hintg]
    apply Finset.sum_congr rfl
    intro a _
    rw [hdirac a]
    by_cases ha : a ∈ W u
    · rw [if_pos ha, MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
        if_pos ha, smul_eq_mul]
    · rw [if_neg ha, smul_zero, MeasureTheory.integral_zero_measure, if_neg ha]
  -- Monotonicity by termwise comparison.
  show Kyprianou.largeJumpProcess P ν N s ω ≤ Kyprianou.largeJumpProcess P ν N t ω
  rw [hformula s hQs, hformula t hQt]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ W s
  · have hat : a ∈ W t := by
      have hsub : W s ⊆ W t :=
        Set.prod_mono (Set.Ioc_subset_Ioc_right (by exact_mod_cast hst)) (Set.Subset.refl _)
      exact hsub ha
    simp [ha, hat]
  · simp only [ha, if_false]
    by_cases hat : a ∈ W t
    · rw [if_pos hat]
      by_cases hc0 : ((N.N ω).restrict (W (Q : ℝ≥0))) {a} = 0
      · simp [hc0]
      · exact mul_nonneg ENNReal.toReal_nonneg (hmass a hc0).2
    · rw [if_neg hat]
