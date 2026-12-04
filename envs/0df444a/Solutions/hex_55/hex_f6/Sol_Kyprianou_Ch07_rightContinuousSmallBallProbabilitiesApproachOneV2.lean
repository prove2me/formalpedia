-- Prove2me | solution 1 for Kyprianou.Ch07.rightContinuousSmallBallProbabilitiesApproachOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:29:56.540713+00:00
-- url     : https://prove2.me/submissions/97ff2695-6cef-4f58-bf2f-f0614582e9cd

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ∀ t, Measurable (X t))
    (hzero : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (q : Nat → NNReal) (hq : Dense (range q))
    (eps : Real) (hε : 0 < eps) :
    ∃ (d : Nat → NNReal) (C : Nat → Set (NNReal → ℝ)),
      (∀ n, 0 < d n) ∧ (∀ n, MeasurableSet (C n)) ∧
      (∀ (n : Nat) (f : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (f ∈ C n ↔ ∀ t < d n, |f t| ≤ eps)) ∧
      (⨆ n, P {w | (fun t => X t w) ∈ C n}) = 1 := by
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let C (n : Nat) : Set (NNReal → Real) :=
    ⋂ k : Nat, if q k < d n then {f | |f (q k)| ≤ eps} else univ
  have hC (n : Nat) : MeasurableSet (C n) := by
    apply MeasurableSet.iInter
    intro k
    split
    · have h : MeasurableSet {x : Real | |x| ≤ eps} := by
        have heq : {x : Real | |x| ≤ eps} = Icc (-eps) eps := by
          ext x
          exact (abs_le : |x| ≤ eps ↔ -eps ≤ x ∧ x ≤ eps)
        rw [heq]
        exact measurableSet_Icc
      have hm : Measurable (fun f : NNReal → Real => f (q k)) := measurable_pi_apply (q k)
      exact hm h
    · exact MeasurableSet.univ
  let path (w : Omega) (t : NNReal) := X t w
  let A (n : Nat) := path ⁻¹' C n
  have hA (n : Nat) : MeasurableSet (A n) :=
    (measurable_pi_lambda _ hX) (hC n)
  have hcover : ∀ᵐ w ∂P, w ∈ ⋃ n, A n := by
    filter_upwards [hzero,hr] with w hz hc
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 0) eps hε
    have ht : ∀ᶠ n in atTop, d n < δ.toNNReal :=
      (tendsto_order.mp hdl).2 _ (Real.toNNReal_pos.mpr hδ)
    obtain ⟨n,hn⟩ := ht.exists
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change path w ∈ C n
    apply mem_iInter.mpr
    intro k
    split
    · rename_i hk
      have hdist : dist (q k) 0 < δ := by
        rw [NNReal.dist_eq]
        simp only [NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact (show (q k : Real) < (δ.toNNReal : Real) from by
          exact_mod_cast hk.trans hn).trans_le (by rw [Real.coe_toNNReal _ hδ.le])
      have hh := hnear (show q k ∈ Ici (0 : NNReal) from mem_Ici.mpr (zero_le : 0 ≤ q k)) hdist
      rw [Real.dist_eq,hz,sub_zero] at hh
      exact hh.le
    · exact mem_univ _

  have hmono : Monotone A := by
    intro n m hnm w hw
    have hd' : d m ≤ d n := by
      unfold d
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    change path w ∈ C m
    apply mem_iInter.mpr
    intro k
    by_cases hk : q k < d m
    · have hkn : q k < d n := hk.trans_le hd'
      have hmem := mem_iInter.mp hw k
      rw [if_pos hkn] at hmem
      rwa [if_pos hk]
    · rw [if_neg hk]
      exact mem_univ _
  have hmass : P (⋃ n, A n) = 1 := by
    rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [hcover] with w hw
    exact propext ⟨fun _ => mem_univ w,fun _ => hw⟩
  refine ⟨d,C,hd,hC,?_,?_⟩
  · intro n f hw
    constructor
    · intro hmem t ht
      have hte : t < d n := ht
      by_contra! hbad
      have hcont : ContinuousWithinAt (fun u => |f u|) (Ici t) t := (hw t).abs
      obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp hcont
        (|f t|-eps) (sub_pos.mpr hbad)
      have hmin : t < min (d n) (t+δ.toNNReal) :=
        lt_min hte (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hδ))
      obtain ⟨v,⟨k,rfl⟩,htq,hqmin⟩ := hq.exists_between hmin
      have hqd : q k < d n := hqmin.trans_le (min_le_left _ _)
      have hdist : dist (q k) t < δ := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htq.le))]
        have hh : (q k : Real) < (t : Real)+(δ.toNNReal : Real) := by
          exact_mod_cast hqmin.trans_le (min_le_right _ _)
        rw [Real.coe_toNNReal _ hδ.le] at hh
        linarith
      have hh := hnear (show q k ∈ Ici t from htq.le) hdist
      rw [Real.dist_eq,abs_lt] at hh
      have hk := mem_iInter.mp hmem k
      rw [if_pos hqd] at hk
      change |f (q k)| ≤ eps at hk
      linarith [hh.1]

    · intro hall
      apply mem_iInter.mpr
      intro k
      by_cases hk : q k < d n
      · rw [if_pos hk]
        exact hall (q k) hk
      · rw [if_neg hk]
        exact mem_univ _
  · change (⨆ n, P (A n)) = 1
    rw [← hmono.measure_iUnion]
    exact hmass

