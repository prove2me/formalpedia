-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.natMarkedPoissonForcesFiniteIntensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:54:57.536001+00:00
-- url     : https://prove2.me/submissions/5d0789fa-8048-4961-a0dc-e2204506b12c

import Theorems.hex_69.hex_72.Thm_Kyprianou_Ch02_poissonFinitePrefixLawForcesInfiniteV1
import Theorems.hex_f6.hex_a2.Thm_Kyprianou_Ch06_markedPoissonMarginalCountLaw
import Theorems.hex_59.hex_df.Thm_Kyprianou_Ch06_markedPoissonCountMonotoneInMarksAllTimesAe
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The original Nat-valued marked-count interface forces finite total sigma-finite mark intensity. Otherwise the finite-intensity prefix counts have diverging Poisson rates yet are bounded by the finite total count, contradicting the Chapter 2 infinite-prefix theorem. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E) [SigmaFinite n]
    (N : Ω → NNReal → Set E → Nat)
    (h : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N) :
    n univ < ⊤ := by
  classical
  by_contra! htop
  have hInf : n univ = ⊤ := top_le_iff.mp htop
  let A : Nat → Set E := spanningSets n
  let C : Nat → Ω → Nat := fun k w => N w 1 (A k)
  let rate : Nat → NNReal := fun k => (n (A k)).toNNReal
  have hC (k : Nat) : Measurable (C k) := h.1 1 (A k) (measurableSet_spanningSets n k)
  have hLaw (k : Nat) : P.map (C k) = poissonMeasure (rate k) := by
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply (hC k) (measurableSet_singleton j)]
    change P {w | N w 1 (A k) = j} = poissonMeasure (rate k) {j}
    simpa [rate, one_mul] using
      Kyprianou.Ch06.markedPoissonMarginalCountLaw P n N h 1 (A k)
        (measurableSet_spanningSets n k) (measure_spanningSets_lt_top n k) j
  have hlim := tendsto_measure_iUnion_atTop (μ := n) (monotone_spanningSets n)
  rw [iUnion_spanningSets,hInf] at hlim
  have hrate : Tendsto rate atTop atTop := by
    apply ENNReal.tendsto_coe_nhds_top.mp
    convert hlim using 1
    funext k
    exact ENNReal.coe_toNNReal (measure_spanningSets_lt_top n k).ne
  let good : Ω → Prop := fun w => ∀ k : Nat, C k w ≤ N w 1 univ
  let f : Ω → ENNReal := fun w => if good w then ↑(N w 1 univ) else ⊤
  have hgood : ∀ᵐ w ∂P, good w := by
    filter_upwards [Kyprianou.Ch06.markedPoissonCountMonotoneInMarksAllTimesAe P n N h] with w hw
    intro k
    exact hw (A k) univ (subset_univ _) 1
  have hdom (k : Nat) (w : Ω) : (C k w : ENNReal) ≤ f w := by
    by_cases hw : good w
    · simpa [f,hw] using hw k
    · simp [f,hw]
  have hInfinite := Kyprianou.Ch02.poissonFinitePrefixLawForcesInfiniteV1 P f C rate hC hLaw hdom hrate
  have hFalse : ∀ᵐ w ∂P, False := by
    filter_upwards [hgood,hInfinite] with w hw hw'
    simp [f,hw] at hw'
  have h0 : P = 0 := by simpa using hFalse
  have h1 := congrArg (fun M : Measure Ω => M univ) h0
  simp at h1
