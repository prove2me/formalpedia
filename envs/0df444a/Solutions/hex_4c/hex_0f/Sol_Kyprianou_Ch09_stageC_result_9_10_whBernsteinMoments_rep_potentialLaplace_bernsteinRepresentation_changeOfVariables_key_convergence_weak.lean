-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_weak
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T00:17:04.818402+00:00
-- url     : https://prove2.me/submissions/835ea501-7dc3-4d53-9b9a-aa0fbe7e24c5

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_3f.hex_5a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
import Theorems.hex_7c.hex_5f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Polynomial

/-- The base-point-1 Post–Widder approximant measures, in the exact
finite-sum form printed in the CONV-WEAK statement. -/
noncomputable def pwMu (f : ℝ → ℝ) (m : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
    (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
      f (1 + (k : ℝ) + (i : ℝ)))).toNNReal • Measure.dirac ((k : ℝ) / m)

/-- KEY-SHIFT at step `h = 1` is exactly B2's Hausdorff hypothesis for the
sequence `a k = f (k + 1)`. -/
theorem hausdorff_hyp (f : ℝ → ℝ)
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
      f (((k + i : ℕ) : ℝ) + 1) := by
  intro j k
  have h := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
    f hf (1 : ℝ) one_pos j k
  have h3 : (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
        f (1 + ((k : ℝ) + (i : ℝ)) * (1 : ℝ)))
      = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) *
        f (((k + i : ℕ) : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    congr 1
    push_cast
    ring
  rwa [h3] at h

/-- `pwMu` is B2-W2's Hausdorff approximant measure for `a k = f (k + 1)`. -/
theorem pwMu_eq (f : ℝ → ℝ) (m : ℕ) :
    pwMu f m = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
      (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (((k + i : ℕ) : ℝ) + 1))).toNNReal • Measure.dirac ((k : ℝ) / m) := by
  unfold pwMu
  apply Finset.sum_congr rfl
  intro k _
  have hw : (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (1 + (k : ℝ) + (i : ℝ)))
      = ∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
        f (((k + i : ℕ) : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    have harg : (1 : ℝ) + (k : ℝ) + (i : ℝ) = ((k + i : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [harg]
  rw [hw]

/-- Integrability on `Icc 0 1` of a continuous, pointwise-bounded function
against a finite measure (the CONV-INT1 `Integrable.mono'` pattern). -/
theorem intOn_of_continuous_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖h u‖ ≤ C) :
    IntegrableOn h (Set.Icc 0 1) ν := by
  haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
    isFiniteMeasure_of_le ν Measure.restrict_le_self
  apply MeasureTheory.Integrable.mono' (integrable_const C)
  · exact hcont.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
    exact hC u hu

/-- The integral of a polynomial against any finite measure is the
coefficient-weighted sum of the moment integrals. -/
theorem poly_integral (p : ℝ[X]) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
      = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
        ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂ν := by
  have hexp : (fun u : ℝ => p.eval u)
      = (fun u : ℝ => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u ^ j) :=
    funext fun u => Polynomial.eval_eq_sum_range u
  rw [hexp, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  · intro j _
    apply intOn_of_continuous_bounded
      (ν := ν) (C := |p.coeff j|)
    · exact (continuous_const.mul (continuous_pow j)).continuousOn
    · exact abs_nonneg _
    · intro u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      have h1 : ‖p.coeff j * u ^ j‖ = |p.coeff j| * u ^ j := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hu0 j)]
      rw [h1]
      calc |p.coeff j| * u ^ j ≤ |p.coeff j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (abs_nonneg _)
        _ = |p.coeff j| := mul_one _

theorem solution :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (γ : Measure ℝ),
      γ (Set.Icc 0 1)ᶜ = 0 →
      IsFiniteMeasure γ →
      (∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
      ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc 0 1) →
        Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, g u
          ∂(∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
            (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
              f ((1 : ℝ) + (k : ℝ) + (i : ℝ)))).toNNReal •
            Measure.dirac ((k : ℝ) / m))) atTop
          (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ)) := by
  intro f hf γ hγ0 hγfin hmom g hg
  haveI := hγfin
  -- B2-W2 data for a k = f (k + 1), transported to pwMu.
  obtain ⟨hsupp', hmass', hmomT'⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_momentTendsto
      (fun k => f ((k : ℝ) + 1)) (hausdorff_hyp f hf)
  have hsupp : ∀ m, pwMu f m (Set.Icc 0 1)ᶜ = 0 := by
    intro m
    rw [pwMu_eq]
    exact hsupp' m
  have hmass : ∀ m, pwMu f m Set.univ = (f 1).toNNReal := by
    intro m
    rw [pwMu_eq]
    have h := hmass' m
    simpa using h
  have hmomT : ∀ j : ℕ, Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMu f m))
      atTop (𝓝 (f ((j : ℝ) + 1))) := by
    intro j
    have h2 : Tendsto (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i *
            ((n - k).choose i : ℝ) * f (((k + i : ℕ) : ℝ) + 1))).toNNReal •
          Measure.dirac ((k : ℝ) / n))) atTop (𝓝 (f ((j : ℝ) + 1))) := hmomT' j
    have hfun : (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i *
            ((n - k).choose i : ℝ) * f (((k + i : ℕ) : ℝ) + 1))).toNNReal •
          Measure.dirac ((k : ℝ) / n)))
        = (fun n => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMu f n)) :=
      funext fun n => by rw [pwMu_eq]
    rw [hfun] at h2
    exact h2
  have hf1 : 0 ≤ f 1 := by
    have h := hausdorff_hyp f hf 0 0
    simpa using h
  have hfin : ∀ m, IsFiniteMeasure (pwMu f m) :=
    fun m => ⟨by rw [hmass m]; exact ENNReal.coe_lt_top⟩
  -- Mass bounds.
  have hγreal : 0 ≤ γ.real Set.univ := ENNReal.toReal_nonneg
  set B : ℝ := f 1 + γ.real Set.univ with hBdef
  have hB0 : 0 ≤ B := add_nonneg hf1 hγreal
  have hmassbound : ∀ m, (pwMu f m).real Set.univ ≤ B := by
    intro m
    have h1 : (pwMu f m).real Set.univ = f 1 := by
      rw [MeasureTheory.measureReal_def, hmass m]
      simp [hf1]
    rw [h1]
    exact le_add_of_nonneg_right hγreal
  have hγbound : γ.real Set.univ ≤ B := le_add_of_nonneg_left hf1
  -- Polynomial integrals converge (moment convergence + linearity).
  have hpoly : ∀ p : ℝ[X], Tendsto
      (fun m => ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)) atTop
      (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)) := by
    intro p
    have htarget := poly_integral p γ
    have hfun : (fun m => ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m))
        = (fun m => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
            ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMu f m)) :=
      funext fun m => by
        haveI := hfin m
        exact poly_integral p (pwMu f m)
    rw [hfun, htarget]
    apply tendsto_finsetSum
    intro j _
    have hmj : Tendsto (fun m => ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂(pwMu f m))
        atTop (𝓝 (∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂γ)) := by
      have h := hmomT j
      rwa [hmom j] at h
    exact hmj.const_mul (p.coeff j)
  -- Boundedness of g on Icc 0 1 (for the integrability side conditions).
  obtain ⟨Cg, hCg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  -- The main ε-argument. First fold the goal's measure into `pwMu`.
  have hgoal : (fun m => ∫ u in Set.Icc (0 : ℝ) 1, g u
        ∂(∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) *
          (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) *
            f ((1 : ℝ) + (k : ℝ) + (i : ℝ)))).toNNReal •
          Measure.dirac ((k : ℝ) / m)))
      = (fun m => ∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMu f m)) :=
    funext fun m => rfl
  rw [hgoal, Metric.tendsto_atTop]
  intro ε hε
  have hδ0 : (0 : ℝ) < ε / (4 * (B + 1)) := by
    apply div_pos hε
    linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg
    (ε / (4 * (B + 1))) hδ0
  set δ : ℝ := ε / (4 * (B + 1)) with hδdef
  have hδ0' : 0 < δ := hδ0
  -- Boundedness of p.eval on Icc 0 1.
  obtain ⟨Cp, hCp⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖p.eval u‖ ≤ C :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc p.continuous.continuousOn
  -- Error-term bound, uniform over the two measures.
  have herr : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ν.real Set.univ ≤ B →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν‖
        ≤ δ * B := by
    intro ν hνfin hν0 hνB
    haveI := hνfin
    have hsub : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
        = ∫ u in Set.Icc (0 : ℝ) 1, (g u - p.eval u) ∂ν := by
      rw [← integral_sub]
      · exact intOn_of_continuous_bounded hg |Cg| (abs_nonneg _)
          (fun u hu => le_trans (hCg u hu) (le_abs_self _))
      · exact intOn_of_continuous_bounded p.continuous.continuousOn |Cp| (abs_nonneg _)
          (fun u hu => le_trans (hCp u hu) (le_abs_self _))
    rw [hsub]
    haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
      isFiniteMeasure_of_le ν Measure.restrict_le_self
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ν.restrict (Set.Icc 0 1)) (f := fun u => g u - p.eval u) (C := δ) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_of_lt (hp u hu))
    refine hnorm.trans ?_
    have hreal : (ν.restrict (Set.Icc 0 1)).real Set.univ ≤ ν.real Set.univ := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ]
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          hνfin.measure_univ_lt_top))
        (ne_of_lt hνfin.measure_univ_lt_top)).2 (measure_mono (Set.subset_univ _))
    exact mul_le_mul_of_nonneg_left (hreal.trans hνB) (le_of_lt hδ0')
  -- Assemble.
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hpoly p)) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hm := hN m hm
  haveI := hfin m
  have hsplit : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMu f m)
        - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ
      = (∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m))
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ) := by ring
  have hδB : δ * B < ε / 4 := by
    rw [hδdef]
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    have h1 : ε / (4 * (B + 1)) * B = ε * B / (4 * (B + 1)) := by ring
    rw [h1, div_lt_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1))]
    have h2 : ε / 4 * (4 * (B + 1)) = ε * (B + 1) := by ring
    rw [h2]
    exact mul_lt_mul_of_pos_left (by linarith) hε
  rw [dist_eq_norm, hsplit]
  calc ‖(∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m))
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ)
        + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ)‖
      ≤ ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)‖
        + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖
        + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂γ‖ := by
        refine le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
    _ ≤ δ * B + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖ + δ * B := by
        apply add_le_add
        · exact add_le_add_left (herr (pwMu f m) (hsupp m) (hmassbound m)) _
        · rw [norm_sub_rev]
          exact herr γ hγ0 hγbound
    _ < ε := by
        have hmid : ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂(pwMu f m)
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂γ‖ < ε / 2 := by
          rwa [dist_eq_norm] at hm
        linarith
