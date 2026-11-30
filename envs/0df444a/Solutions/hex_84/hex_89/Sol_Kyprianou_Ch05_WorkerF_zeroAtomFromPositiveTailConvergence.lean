-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.zeroAtomFromPositiveTailConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:18.1328+00:00
-- url     : https://prove2.me/submissions/e4b1afb8-eda1-42ba-8291-0990c02c9a45

import Theorems.hex_6c.hex_fc.Thm_Kyprianou_Ch05_WorkerF_potentialCumulativeZeroRight
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Positive-threshold tail convergence and absence of nonpositive mass in the limiting probability measure force every nonnegative zero-atom contribution bounded by the complementary tails to converge to zero. -/
theorem solution
    (G : Measure ℝ) [IsProbabilityMeasure G] (p : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (hG : G (Iic 0) = 0)
    (hn : ∀ᶠ x in atTop, 0 ≤ p x)
    (hb : ∀ u : ℝ, 0 < u → ∀ᶠ x in atTop, p x ≤ 1-R u x)
    (ht : ∀ u : ℝ, 0 < u → Tendsto (R u) atTop (nhds ((G (Ioi u)).toReal))) :
    Tendsto p atTop (nhds 0) := by
  have hsmall := Kyprianou.Ch05.WorkerF.potentialCumulativeZeroRight G hG
  apply tendsto_order.2
  refine ⟨fun b hb0 => hn.mono (fun x hx => hb0.trans_le hx),?_⟩
  intro b hb0
  have he : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < u ∧ (G (Iic u)).toReal < b/2 := by
    have hpos : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0), 0 < u := self_mem_nhdsWithin
    exact hpos.and ((tendsto_order.1 hsmall).2 (b/2) (by linarith))
  obtain ⟨u,hu,huSmall⟩ := he.exists
  have hsum := measure_add_measure_compl (μ := G) (measurableSet_Iic (a := u))
  rw [compl_Iic,measure_univ] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at hreal
  have hlim := (ht u hu).const_sub 1
  have hev := (tendsto_order.1 hlim).2 b (by linarith)
  filter_upwards [hb u hu,hev] with x h1 h2
  exact h1.trans_lt h2
