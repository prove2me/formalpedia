-- Prove2me | solution 1 for DbarRegularity.eqOn_zero_of_sobolevNorm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:42:15.138412+00:00
-- url     : https://prove2.me/submissions/b8404ea6-9f63-45ae-92bd-d8e6edef97f7

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib



namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

theorem sobolevNorm_const_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (c : ℝ) (f : ℂ → E) (hf : ContDiffOn ℝ k f U) :
    sobolevNorm k p U (c • f) = ‖c‖ₑ * sobolevNorm k p U f := by
  unfold sobolevNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : (j : WithTop ℕ∞) ≤ k := by
    have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact Nat.cast_le.2 h
  have heq : iteratedFDeriv ℝ j (c • f) =ᵐ[volume.restrict U] c • iteratedFDeriv ℝ j f := by
    refine (ae_restrict_iff' hU.measurableSet).2 (Filter.Eventually.of_forall fun z hz => ?_)
    have h1 : ContDiffAt ℝ j f z := ((hf.contDiffAt (hU.mem_nhds hz))).of_le hjk
    rw [Pi.smul_apply]
    exact iteratedFDeriv_const_smul_apply h1
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_const_smul c (iteratedFDeriv ℝ j f) p _

theorem sobolevNorm_lt_top_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (c : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ k f (closedBall c r)) :
    sobolevNorm k p (ball c r) f < ⊤ := by
  unfold sobolevNorm
  refine ENNReal.sum_lt_top.2 fun j hj => ?_
  have hjk : (j : WithTop ℕ∞) ≤ k := by
    have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact Nat.cast_le.2 h
  have hU : UniqueDiffOn ℝ (closedBall c r) :=
    uniqueDiffOn_convex (convex_closedBall c r) (by
      rw [interior_closedBall c hr.ne']; exact ⟨c, mem_ball_self hr⟩)
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ j f (closedBall c r)) (closedBall c r) :=
    (hf.of_le hjk).continuousOn_iteratedFDerivWithin le_rfl hU
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont
  have heq : ∀ z ∈ ball c r,
      iteratedFDeriv ℝ j f z = iteratedFDerivWithin ℝ j f (closedBall c r) z := by
    intro z hz
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hz]
    have h := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (n := j) (f := f) (s := closedBall c r)
      isOpen_ball hz
    rw [← h, Set.inter_eq_right.2 ball_subset_closedBall]
  have hcb : ContinuousOn (iteratedFDeriv ℝ j f) (ball c r) :=
    (hcont.mono ball_subset_closedBall).congr heq
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ j f) (volume.restrict (ball c r)) :=
    hcb.aestronglyMeasurable measurableSet_ball
  haveI : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem : MemLp (iteratedFDeriv ℝ j f) p (volume.restrict (ball c r)) := by
    refine MemLp.of_bound hmeas M ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [heq z hz]; exact hM z (ball_subset_closedBall hz)
  exact hmem.eLpNorm_lt_top

theorem eqOn_zero_of_sobolevNorm_eq_zero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) (U : Set ℂ) (hU : IsOpen U) (f : ℂ → E)
    (hf : ContinuousOn f U) (h0 : sobolevNorm k p U f = 0) :
    Set.EqOn f 0 U := by
  unfold sobolevNorm at h0
  have h1 := (Finset.sum_eq_zero_iff.1 h0) 0 (by simp)
  have h2 : eLpNorm f p (volume.restrict U) = 0 := by
    rw [← h1]
    exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun z => norm_iteratedFDeriv_zero.symm)
  have hmeas : AEStronglyMeasurable f (volume.restrict U) := hf.aestronglyMeasurable hU.measurableSet
  have hae := (eLpNorm_eq_zero_iff hmeas hp).1 h2
  exact Measure.eqOn_of_ae_eq hae hf continuousOn_const
    (by rw [hU.interior_eq]; exact subset_closure)

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) (U : Set ℂ) (hU : IsOpen U) (f : ℂ → E)
    (hf : ContinuousOn f U) (h0 : sobolevNorm k p U f = 0) :
    Set.EqOn f 0 U :=
  eqOn_zero_of_sobolevNorm_eq_zero_aux k p hp U hU f hf h0
