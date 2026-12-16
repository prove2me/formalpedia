-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:03:28.867474+00:00
-- url     : https://prove2.me/submissions/20d63d3a-ed4d-4b70-b1ff-4775a5d9d0e0

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_9d.hex_68.Thm_Chemotaxis_Paper3_compactMax_dini_of_argmax_upperBound

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The spatial minimum is attained and bounds slices from below. -/
theorem sliceMin_isMinOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sInf (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have := hF (t, x) ⟨ht, hx⟩
    exact (this.comp (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sInf_mem hne
  exact ⟨x, hx, hxeq⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Continuity of the minimum trajectory** on a compact slab. -/
theorem sliceMin_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sInf (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  -- Uniform continuity on the compact slab.
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  -- One-sided estimate `m s ≤ m t + ε/2` (and symmetrically).
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sInf (F r '' Set.Icc (0:ℝ) 1)
        ≤ sInf (F r' '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMin_isMinOn hr' hF
    have hbdd : BddBelow (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddBelow
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : sInf (F r '' Set.Icc (0:ℝ) 1) ≤ F r x' := csInf_le hbdd hmem
    have h2 : dist (F r x') (F r' x') < ε / 2 := by
      have := hmod (r, x') ⟨hr, hx'⟩ (r', x') ⟨hr', hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r x' ≤ F r' x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey s t hs ht hst
  have hbwd := hkey t s ht hs (by rwa [dist_comm])
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The spatial maximum is attained and bounds slices from above. -/
theorem sliceMax_isMaxOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sSup (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hF (t, x) ⟨ht, hx⟩).comp
      (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sSup_mem hne
  exact ⟨x, hx, hxeq⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Continuity of the maximum trajectory** on a compact slab. -/
theorem sliceMax_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sSup (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sSup (F r' '' Set.Icc (0:ℝ) 1)
        ≤ sSup (F r '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMax_isMaxOn hr' hF
    have hbdd : BddAbove (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddAbove
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : F r x' ≤ sSup (F r '' Set.Icc (0:ℝ) 1) := le_csSup hbdd hmem
    have h2 : dist (F r' x') (F r x') < ε / 2 := by
      have := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg, dist_comm]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r' x' ≤ F r x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey t s ht hs (by rwa [dist_comm])
  have hbwd := hkey s t hs ht hst
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The equilibrium lies between the two clamped envelopes. -/
theorem intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) :
    intervalDomain_clampedLower uStar u t ≤ uStar ∧
      uStar ≤ intervalDomain_clampedUpper uStar u t := by
  exact ⟨min_le_left _ _, le_max_left _ _⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- General-`m` slice-minimum positivity (the `sliceMin_pos_of_solution`
analogue for the faithful equation; regularity-only). -/
theorem intervalDomainM_sliceMin_pos_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 < sInf (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) := by
  have hslice_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) := by
    obtain ⟨_, _, _, _, h7, _, _⟩ := hsol.regularity
    exact (h7 t ⟨ht0, htT⟩).1.1.continuousOn
  have himg : IsCompact (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice_cont
  have hne : (intervalDomainLift (u t) '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨intervalDomainLift (u t) 0,
      Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := himg.sInf_mem hne
  rw [← hx0_eq, intervalDomainLift, dif_pos hx0_mem]
  exact hsol.u_pos_prime ht0 htT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every envelope choice is positive at a positive classical time. -/
theorem intervalDomainM_equilibriumChoiceValue_pos
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      0 < intervalDomain_equilibriumChoiceValue uStar u t q := by
  rintro (z | x)
  · simpa using huStar
  · simpa using hsol.u_pos_prime ht.1 ht.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped lower envelope stays strictly positive on every classical
positive-time slice. -/
theorem intervalDomainM_clampedLower_pos
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    0 < intervalDomain_clampedLower uStar u t := by
  rw [intervalDomain_clampedLower]
  exact lt_min huStar (intervalDomainM_sliceMin_pos_of_solution hsol ht.1 ht.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every equilibrium/spatial choice lies between the clamped envelopes. -/
theorem intervalDomainM_equilibriumChoiceValue_mem_clamped
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      intervalDomain_clampedLower uStar u t ≤
          intervalDomain_equilibriumChoiceValue uStar u t q ∧
        intervalDomain_equilibriumChoiceValue uStar u t q ≤
          intervalDomain_clampedUpper uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  rintro (z | x)
  · exact intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
      uStar u t
  · have hmem : intervalDomainLift (u t) x.1 ∈
        intervalDomainLift (u t) '' Icc (0 : ℝ) 1 :=
      Set.mem_image_of_mem _ x.2
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    constructor
    · exact (min_le_right uStar _).trans
        (by simpa [hlift] using csInf_le himg.bddBelow hmem)
    · have hle : u t x ≤
          sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) := by
        simpa [hlift] using le_csSup himg.bddAbove hmem
      exact hle.trans (le_max_right uStar _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped upper envelope is realized by one compact envelope choice. -/
theorem intervalDomainM_exists_choiceValue_eq_clampedUpper
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ q : intervalRectangleEnvelopeChoice,
      intervalDomain_equilibriumChoiceValue uStar u t q =
        intervalDomain_clampedUpper uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (intervalDomainLift (u t) '' Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  by_cases hle : uStar ≤ sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1)
  · obtain ⟨y, hy, hyeq⟩ := himg.sSup_mem hne
    let x : intervalDomainPoint := ⟨y, hy⟩
    refine ⟨Sum.inr x, ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inr,
      intervalDomain_clampedUpper, max_eq_right hle]
    simpa [x, intervalDomainLift, hy] using hyeq
  · refine ⟨Sum.inl (), ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inl,
      intervalDomain_clampedUpper,
      max_eq_left (le_of_not_ge hle)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped lower envelope is realized by one compact envelope choice. -/
theorem intervalDomainM_exists_choiceValue_eq_clampedLower
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ q : intervalRectangleEnvelopeChoice,
      intervalDomain_equilibriumChoiceValue uStar u t q =
        intervalDomain_clampedLower uStar u t := by
  obtain ⟨_, _, _, _, hclosed, _, _⟩ := hsol.regularity
  have hslice : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hclosed t ht).1.1.continuousOn
  have himg : IsCompact
      (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (intervalDomainLift (u t) '' Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).image _
  by_cases hle : sInf (intervalDomainLift (u t) '' Icc (0 : ℝ) 1) ≤ uStar
  · obtain ⟨y, hy, hyeq⟩ := himg.sInf_mem hne
    let x : intervalDomainPoint := ⟨y, hy⟩
    refine ⟨Sum.inr x, ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inr,
      intervalDomain_clampedLower, min_eq_right hle]
    simpa [x, intervalDomainLift, hy] using hyeq
  · refine ⟨Sum.inl (), ?_⟩
    rw [intervalDomain_equilibriumChoiceValue_inl,
      intervalDomain_clampedLower,
      min_eq_left (le_of_not_ge hle)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The compact-choice maximum is exactly the clamped logarithmic gap. -/
theorem intervalDomainM_rectangleLogGapChoice_sSup_eq
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    sSup (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice)) =
      intervalDomain_rectangleLogGap uStar u t := by
  obtain ⟨qhi, hqhi⟩ :=
    intervalDomainM_exists_choiceValue_eq_clampedUpper
      (uStar := uStar) hsol ht
  obtain ⟨qlo, hqlo⟩ :=
    intervalDomainM_exists_choiceValue_eq_clampedLower
      (uStar := uStar) hsol ht
  let qstar : intervalRectangleGapChoice := (qhi, qlo)
  have hqstar : intervalDomain_rectangleLogGapChoice uStar u t qstar =
      intervalDomain_rectangleLogGap uStar u t := by
    simp [qstar, intervalDomain_rectangleLogGapChoice,
      intervalDomain_rectangleLogGap, hqhi, hqlo]
  have hall : ∀ q : intervalRectangleGapChoice,
      intervalDomain_rectangleLogGapChoice uStar u t q ≤
        intervalDomain_rectangleLogGap uStar u t := by
    intro q
    have hbhi := (intervalDomainM_equilibriumChoiceValue_mem_clamped
      (uStar := uStar) hsol ht q.1).2
    have hblo := (intervalDomainM_equilibriumChoiceValue_mem_clamped
      (uStar := uStar) hsol ht q.2).1
    have hvhi := intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.1
    have hlo := intervalDomainM_clampedLower_pos huStar hsol ht
    have hloghi := Real.log_le_log hvhi hbhi
    have hloglo := Real.log_le_log hlo hblo
    simp only [intervalDomain_rectangleLogGapChoice,
      intervalDomain_rectangleLogGap]
    linarith
  have hmem : intervalDomain_rectangleLogGapChoice uStar u t qstar ∈
      intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice) :=
    Set.mem_image_of_mem _ (Set.mem_univ qstar)
  have hbdd : BddAbove
      (intervalDomain_rectangleLogGapChoice uStar u t ''
        (Set.univ : Set intervalRectangleGapChoice)) :=
    ⟨intervalDomain_rectangleLogGap uStar u t, by
      rintro _ ⟨q, _, rfl⟩
      exact hall q⟩
  apply le_antisymm
  · apply csSup_le ⟨_, hmem⟩
    rintro _ ⟨q, _, rfl⟩
    exact hall q
  · rw [← hqstar]
    exact le_csSup hbdd hmem
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of one equilibrium/spatial choice on a closed
positive-time slab. -/
theorem intervalDomainM_equilibriumChoiceValue_jointContinuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn
      (Function.uncurry (intervalDomain_equilibriumChoiceValue uStar u))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleEnvelopeChoice)) := by
  let Time := {t : ℝ // t ∈ Icc a b}
  obtain ⟨_, _, _, _, _, _, hjoint⟩ := hsol.regularity
  have hU : Continuous (fun z : Time × intervalDomainPoint =>
      u z.1.1 z.2) := by
    have hbase := continuousOn_iff_continuous_domRestrict.mp
      (hjoint.1.mono (Set.prod_mono hab (le_refl _)))
    have hmap : Continuous (fun z : Time × intervalDomainPoint =>
        (⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩ :
          ↑(Icc a b ×ˢ Icc (0 : ℝ) 1))) := by
      exact Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    have hc := hbase.comp hmap
    change Continuous (fun z : Time × intervalDomainPoint =>
      intervalDomainLift (u z.1.1) z.2.1) at hc
    convert hc using 1
    funext z
    simp [intervalDomainLift]
  let leftValue : Time × Unit → ℝ := fun _ => uStar
  let rightValue : Time × intervalDomainPoint → ℝ :=
    fun z => u z.1.1 z.2
  let value : Time × intervalRectangleEnvelopeChoice → ℝ :=
    fun z => intervalDomain_equilibriumChoiceValue uStar u z.1.1 z.2
  have hvalue : Continuous value := by
    have hsum : Continuous (Sum.elim leftValue rightValue) :=
      Continuous.sumElim continuous_const hU
    let e : Time × (Unit ⊕ intervalDomainPoint) ≃ₜ
        (Time × Unit) ⊕ (Time × intervalDomainPoint) :=
      Homeomorph.prodSumDistrib
    have heq : value =
        (Sum.elim leftValue rightValue) ∘ e := by
      funext z
      rcases z with ⟨t, q⟩
      rcases q with z | x <;> rfl
    rw [heq]
    exact hsum.comp e.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous
      (fun z : ↑(Icc a b ×ˢ
          (Set.univ : Set intervalRectangleEnvelopeChoice)) =>
        ((⟨z.1.1, z.2.1⟩ : Time), z.1.2)) := by
    fun_prop
  exact hvalue.comp hmap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the compact-choice logarithmic spread on a closed
positive-time slab. -/
theorem intervalDomainM_rectangleLogGapChoice_jointContinuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn
      (Function.uncurry (intervalDomain_rectangleLogGapChoice uStar u))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)) := by
  let S : Set (ℝ × intervalRectangleGapChoice) :=
    Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)
  have hv := intervalDomainM_equilibriumChoiceValue_jointContinuousOn
    (uStar := uStar) hsol hab
  have hmapTop : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.1)) S :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmapBot : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.2)) S :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have htop : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice =>
        intervalDomain_equilibriumChoiceValue uStar u z.1 z.2.1) S := by
    apply hv.comp hmapTop
    intro z hz
    change z.1 ∈ Icc a b ∧ z.2 ∈ Set.univ at hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hbot : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice =>
        intervalDomain_equilibriumChoiceValue uStar u z.1 z.2.2) S := by
    apply hv.comp hmapBot
    intro z hz
    change z.1 ∈ Icc a b ∧ z.2 ∈ Set.univ at hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have htopLog := htop.log (fun z hz => ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol
      (hab hz.1) z.2.1))
  have hbotLog := hbot.log (fun z hz => ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol
      (hab hz.1) z.2.2))
  exact htopLog.sub hbotLog
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Continuity of the clamped logarithmic gap on every closed positive-time
window. -/
theorem intervalDomainM_rectangleLogGap_continuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn (intervalDomain_rectangleLogGap uStar u) (Icc a b) := by
  obtain ⟨_, _, _, _, _, _, hjoint⟩ := hsol.regularity
  have hFab : ContinuousOn
      (Function.uncurry (fun t y => intervalDomainLift (u t) y))
      (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hjoint.1.mono (Set.prod_mono hab (le_refl _))
  have hmax : ContinuousOn
      (fun t => sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
      (Icc a b) := sliceMax_continuousOn hFab
  have hmin : ContinuousOn
      (fun t => sInf (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
      (Icc a b) := sliceMin_continuousOn hFab
  have hupper : ContinuousOn (intervalDomain_clampedUpper uStar u)
      (Icc a b) := by
    intro t ht
    exact (continuousWithinAt_const.max (hmax t ht))
  have hlower : ContinuousOn (intervalDomain_clampedLower uStar u)
      (Icc a b) := by
    intro t ht
    exact (continuousWithinAt_const.min (hmin t ht))
  have hupperLog := hupper.log (fun t ht => ne_of_gt
    (huStar.trans_le
      (intervalDomain_clampedLower_le_equilibrium_le_clampedUpper
        uStar u t).2))
  have hlowerLog := hlower.log (fun t ht => ne_of_gt
    (intervalDomainM_clampedLower_pos huStar hsol (hab ht)))
  exact hupperLog.sub hlowerLog
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact derivative of one equilibrium/spatial envelope choice. -/
theorem intervalDomainM_equilibriumChoiceValue_hasDerivAt
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∀ q : intervalRectangleEnvelopeChoice,
      HasDerivAt
        (fun s => intervalDomain_equilibriumChoiceValue uStar u s q)
        (intervalDomain_equilibriumChoiceSlope u t q) t := by
  obtain ⟨_, htime, _, _, _, _, _⟩ := hsol.regularity
  rintro (z | x)
  · simpa [intervalDomain_equilibriumChoiceValue,
      intervalDomain_equilibriumChoiceSlope] using
      (hasDerivAt_const (x := t) (c := uStar))
  · simpa [intervalDomain_equilibriumChoiceValue,
      intervalDomain_equilibriumChoiceSlope] using
      ((htime x t ht).1.1.hasDerivAt)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact derivative of the logarithmic choice spread. -/
theorem intervalDomainM_rectangleLogGapChoice_hasDerivAt
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (q : intervalRectangleGapChoice) :
    HasDerivAt
      (fun s => intervalDomain_rectangleLogGapChoice uStar u s q)
      (intervalDomain_rectangleLogGapChoiceSlope uStar u t q) t := by
  have htop := intervalDomainM_equilibriumChoiceValue_hasDerivAt
    (uStar := uStar) hsol ht q.1
  have hbot := intervalDomainM_equilibriumChoiceValue_hasDerivAt
    (uStar := uStar) hsol ht q.2
  have htop0 := ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.1)
  have hbot0 := ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol ht q.2)
  exact (htop.log htop0).sub (hbot.log hbot0)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The `deriv` selected by Lean is the explicit logarithmic choice slope. -/
theorem intervalDomainM_rectangleLogGapChoice_deriv_eq
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (q : intervalRectangleGapChoice) :
    deriv (fun s => intervalDomain_rectangleLogGapChoice uStar u s q) t =
      intervalDomain_rectangleLogGapChoiceSlope uStar u t q :=
  (intervalDomainM_rectangleLogGapChoice_hasDerivAt
    huStar hsol ht q).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the exact envelope-choice slope on a closed
positive-time slab. -/
theorem intervalDomainM_equilibriumChoiceSlope_jointContinuousOn
    {p : CM2Params} {T a b : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn
      (Function.uncurry (intervalDomain_equilibriumChoiceSlope u))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleEnvelopeChoice)) := by
  let Time := {t : ℝ // t ∈ Icc a b}
  obtain ⟨_, _, _, _, _, hderivJoint, _⟩ := hsol.regularity
  have hUt : Continuous (fun z : Time × intervalDomainPoint =>
      deriv (fun s => u s z.2) z.1.1) := by
    have hbase := continuousOn_iff_continuous_domRestrict.mp
      (hderivJoint.1.mono (Set.prod_mono hab (le_refl _)))
    have hmap : Continuous (fun z : Time × intervalDomainPoint =>
        (⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩ :
          ↑(Icc a b ×ˢ Icc (0 : ℝ) 1))) := by
      exact Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    have hc := hbase.comp hmap
    change Continuous (fun z : Time × intervalDomainPoint =>
      deriv (fun s => intervalDomainLift (u s) z.2.1) z.1.1) at hc
    have heq : (fun z : Time × intervalDomainPoint =>
        deriv (fun s => intervalDomainLift (u s) z.2.1) z.1.1) =
        fun z => deriv (fun s => u s z.2) z.1.1 := by
      funext z
      congr 1
      funext s
      simp [intervalDomainLift]
    rw [heq] at hc
    exact hc
  let leftSlope : Time × Unit → ℝ := fun _ => 0
  let rightSlope : Time × intervalDomainPoint → ℝ :=
    fun z => deriv (fun s => u s z.2) z.1.1
  let slope : Time × intervalRectangleEnvelopeChoice → ℝ :=
    fun z => intervalDomain_equilibriumChoiceSlope u z.1.1 z.2
  have hslope : Continuous slope := by
    have hsum : Continuous (Sum.elim leftSlope rightSlope) :=
      Continuous.sumElim continuous_const hUt
    let e : Time × (Unit ⊕ intervalDomainPoint) ≃ₜ
        (Time × Unit) ⊕ (Time × intervalDomainPoint) :=
      Homeomorph.prodSumDistrib
    have heq : slope = (Sum.elim leftSlope rightSlope) ∘ e := by
      funext z
      rcases z with ⟨t, q⟩
      rcases q with z | x <;> rfl
    rw [heq]
    exact hsum.comp e.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous
      (fun z : ↑(Icc a b ×ˢ
          (Set.univ : Set intervalRectangleEnvelopeChoice)) =>
        ((⟨z.1.1, z.2.1⟩ : Time), z.1.2)) := by
    fun_prop
  exact hslope.comp hmap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the explicit logarithmic choice slope. -/
theorem intervalDomainM_rectangleLogGapChoiceSlope_jointContinuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn
      (Function.uncurry (intervalDomain_rectangleLogGapChoiceSlope uStar u))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)) := by
  let S : Set (ℝ × intervalRectangleGapChoice) :=
    Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)
  have hv := intervalDomainM_equilibriumChoiceValue_jointContinuousOn
    (uStar := uStar) hsol hab
  have hs := intervalDomainM_equilibriumChoiceSlope_jointContinuousOn hsol hab
  have hmapTop : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.1)) S :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmapBot : ContinuousOn
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.2)) S :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hmapsTop : MapsTo
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.1)) S
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleEnvelopeChoice)) := by
    intro z hz
    change z.1 ∈ Icc a b ∧ z.2 ∈ Set.univ at hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hmapsBot : MapsTo
      (fun z : ℝ × intervalRectangleGapChoice => (z.1, z.2.2)) S
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleEnvelopeChoice)) := by
    intro z hz
    change z.1 ∈ Icc a b ∧ z.2 ∈ Set.univ at hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hvTop := hv.comp hmapTop hmapsTop
  have hvBot := hv.comp hmapBot hmapsBot
  have hsTop := hs.comp hmapTop hmapsTop
  have hsBot := hs.comp hmapBot hmapsBot
  have htop := hsTop.div hvTop (fun z hz => ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol
      (hab hz.1) z.2.1))
  have hbot := hsBot.div hvBot (fun z hz => ne_of_gt
    (intervalDomainM_equilibriumChoiceValue_pos huStar hsol
      (hab hz.1) z.2.2))
  exact htop.sub hbot
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The actual `deriv` field required by compact Danskin is jointly continuous. -/
theorem intervalDomainM_rectangleLogGapChoice_deriv_jointContinuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T) :
    ContinuousOn
      (Function.uncurry (fun s q =>
        deriv (fun r => intervalDomain_rectangleLogGapChoice uStar u r q) s))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)) := by
  have hs := intervalDomainM_rectangleLogGapChoiceSlope_jointContinuousOn
    huStar hsol hab
  apply hs.congr
  intro z hz
  exact (intervalDomainM_rectangleLogGapChoice_deriv_eq
    huStar hsol (hab hz.1) z.2)
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (g : ℝ → ℝ) (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T)
    (hargmax : ∀ s ∈ Icc a b, ∀ choice : intervalRectangleGapChoice,
      intervalDomain_rectangleLogGapChoice uStar u s choice =
          sSup (intervalDomain_rectangleLogGapChoice uStar u s ''
            (Set.univ : Set intervalRectangleGapChoice)) →
        deriv (fun r => intervalDomain_rectangleLogGapChoice
            uStar u r choice) s ≤ g s) :
    ∀ x ∈ Ico a b, ∀ r : ℝ,
      g x < r →
        ∃ᶠ z in nhdsWithin x (Ioi x),
          (z - x)⁻¹ *
            (intervalDomain_rectangleLogGap uStar u z -
              intervalDomain_rectangleLogGap uStar u x) < r := by
  let xzero : intervalDomainPoint :=
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let : MetricSpace intervalDomainPoint :=
    inferInstanceAs (MetricSpace (Set.Icc (0 : ℝ) 1))
  let : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric _
  let : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty intervalDomainPoint := ⟨xzero⟩
  let hcompactEnvelope : CompactSpace intervalRectangleEnvelopeParameter :=
    inferInstance
  let hcompactGap : CompactSpace intervalRectangleGapParameter := inferInstance
  have hdecode : Continuous intervalRectangleEnvelopeParameterChoice := by
    have hs : IsClopen
        {q : intervalRectangleEnvelopeParameter | q.1 = true} :=
      (isClopen_discrete ({true} : Set Bool)).preimage continuous_fst
    unfold intervalRectangleEnvelopeParameterChoice
    apply Continuous.if
    · intro q hq
      rw [hs.frontier_eq] at hq
      simp at hq
    · exact continuous_const
    · exact continuous_inr.comp continuous_snd
  have hdecodePair : Continuous intervalRectangleGapParameterChoice := by
    exact (hdecode.comp continuous_fst).prodMk
      (hdecode.comp continuous_snd)
  have hdecode_surjective :
      Function.Surjective intervalRectangleEnvelopeParameterChoice := by
    intro q
    rcases q with z | x
    · exact ⟨(true, xzero), by
        simp [intervalRectangleEnvelopeParameterChoice]⟩
    · exact ⟨(false, x), by
        simp [intervalRectangleEnvelopeParameterChoice]⟩
  have hdecodePair_surjective :
      Function.Surjective intervalRectangleGapParameterChoice := by
    rintro ⟨qhi, qlo⟩
    obtain ⟨phi, hphi⟩ := hdecode_surjective qhi
    obtain ⟨plo, hplo⟩ := hdecode_surjective qlo
    refine ⟨(phi, plo), ?_⟩
    simp [intervalRectangleGapParameterChoice, hphi, hplo]
  let F : ℝ → intervalRectangleGapParameter → ℝ :=
    fun s q => intervalDomain_rectangleLogGapChoice uStar u s
      (intervalRectangleGapParameterChoice q)
  have himage : ∀ s : ℝ,
      F s '' (Set.univ : Set intervalRectangleGapParameter) =
        intervalDomain_rectangleLogGapChoice uStar u s ''
          (Set.univ : Set intervalRectangleGapChoice) := by
    intro s
    apply Set.Subset.antisymm
    · rintro y ⟨q, -, rfl⟩
      exact ⟨intervalRectangleGapParameterChoice q, Set.mem_univ _, rfl⟩
    · rintro y ⟨q, -, rfl⟩
      obtain ⟨r, hr⟩ := hdecodePair_surjective q
      refine ⟨r, Set.mem_univ _, ?_⟩
      simp only [F]
      rw [hr]
  have hFbase := intervalDomainM_rectangleLogGapChoice_jointContinuousOn
    huStar hsol hab
  have hparameterMap : Continuous
      (fun z : ℝ × intervalRectangleGapParameter =>
        (z.1, intervalRectangleGapParameterChoice z.2)) :=
    continuous_fst.prodMk (hdecodePair.comp continuous_snd)
  have hparameterMapsTo : MapsTo
      (fun z : ℝ × intervalRectangleGapParameter =>
        (z.1, intervalRectangleGapParameterChoice z.2))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapParameter))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapChoice)) := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hF : ContinuousOn (Function.uncurry F)
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapParameter)) := by
    have hc := hFbase.comp hparameterMap.continuousOn hparameterMapsTo
    exact hc
  have hsliceCont : ∀ q : intervalRectangleGapParameter,
      ContinuousOn (fun s => F s q) (Icc a b) := by
    intro q
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, Set.mem_univ q⟩)
  have hsliceDiff : ∀ q : intervalRectangleGapParameter, ∀ s ∈ Ioo a b,
      HasDerivAt (fun r => F r q) (deriv (fun r => F r q) s) s := by
    intro q s hs
    have hst : s ∈ Ioo (0 : ℝ) T := hab (Ioo_subset_Icc_self hs)
    have hderiv : deriv (fun r => F r q) s =
        intervalDomain_rectangleLogGapChoiceSlope uStar u s
          (intervalRectangleGapParameterChoice q) := by
      simpa [F] using intervalDomainM_rectangleLogGapChoice_deriv_eq
        huStar hsol hst (intervalRectangleGapParameterChoice q)
    rw [hderiv]
    simpa [F] using intervalDomainM_rectangleLogGapChoice_hasDerivAt
      huStar hsol hst (intervalRectangleGapParameterChoice q)
  have hM : ContinuousOn
      (fun s => sSup (F s ''
        (Set.univ : Set intervalRectangleGapParameter))) (Icc a b) := by
    have hg := intervalDomainM_rectangleLogGap_continuousOn huStar hsol hab
    apply hg.congr
    intro s hs
    change sSup (F s '' (Set.univ : Set intervalRectangleGapParameter)) = _
    rw [himage s]
    exact intervalDomainM_rectangleLogGapChoice_sSup_eq
      huStar hsol (hab hs)
  have hdFbase := intervalDomainM_rectangleLogGapChoice_deriv_jointContinuousOn
    huStar hsol hab
  have hdF : ContinuousOn
      (Function.uncurry (fun (s : ℝ) (q : intervalRectangleGapParameter) =>
        deriv (fun r => F r q) s))
      (Icc a b ×ˢ (Set.univ : Set intervalRectangleGapParameter)) := by
    have hc := hdFbase.comp hparameterMap.continuousOn hparameterMapsTo
    exact hc
  have hbnd : ∀ s ∈ Icc a b, ∀ q : intervalRectangleGapParameter,
      F s q = sSup (F s ''
          (Set.univ : Set intervalRectangleGapParameter)) →
        deriv (fun r => F r q) s ≤ g s := by
    intro s hs q harg
    rw [himage s] at harg
    have hbase := hargmax s hs
      (intervalRectangleGapParameterChoice q) harg
    simpa [F] using hbase
  have hraw := @compactMax_dini_of_argmax_upperBound
    intervalRectangleGapParameter
    (inferInstance : PseudoMetricSpace intervalRectangleGapParameter)
    hcompactGap
    (inferInstance : Nonempty intervalRectangleGapParameter)
    F g a b
    hF hsliceCont hsliceDiff hM hdF hbnd
  intro x hx r hr
  have hfreq := hraw x hx r hr
  have hxIcc : x ∈ Icc a b := Ico_subset_Icc_self hx
  have hev : ∀ᶠ z in nhdsWithin x (Ioi x), z ∈ Icc a b := by
    have hmem : Ioo x b ∈ nhdsWithin x (Ioi x) := by
      rw [← Ioi_inter_Iio]
      exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
    filter_upwards [hmem] with z hz
    exact ⟨le_trans hx.1 hz.1.le, hz.2.le⟩
  refine (hfreq.and_eventually hev).mono ?_
  rintro z ⟨hz, hzmem⟩
  rw [himage z, intervalDomainM_rectangleLogGapChoice_sSup_eq
      huStar hsol (hab hzmem),
    himage x, intervalDomainM_rectangleLogGapChoice_sSup_eq
      huStar hsol (hab hxIcc)] at hz
  exact hz
