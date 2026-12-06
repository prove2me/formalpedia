-- Prove2me | solution 1 for DbarRegularity.sobolevNorm_le_of_eq_clm_apply
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T22:07:23.964482+00:00
-- url     : https://prove2.me/submissions/6c12c298-8825-46d5-a9be-8511d1674755

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib



namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

theorem mul_eLpNorm_const_mul_norm_le {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (c : ℝ≥0)
    (g : ℂ → E) :
    eLpNorm (fun z => (c : ℝ) * ‖g z‖) p (volume.restrict (ball 0 1)) ≤
      c * eLpNorm g p (volume.restrict (ball 0 1)) := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict (ball (0 : ℂ) 1)) (p := p)
    (f := fun z => (c : ℝ) * ‖g z‖) (g := g) (c := c) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity)])
  simpa using h

theorem sobolevNorm_le_of_eq_clm_apply_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (M : ℂ → E →L[ℝ] F) (hM : ContDiffOn ℝ k M (closedBall 0 1)) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → E) (h : ℂ → F), ContDiffOn ℝ k f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h z = M z (f z)) →
      sobolevNorm k p (ball 0 1) h ≤ C * sobolevNorm k p (ball 0 1) f := by
  classical
  set U : Set ℂ := ball 0 1 with hU
  set μ : Measure ℂ := volume.restrict U with hμ
  have hUo : IsOpen U := isOpen_ball
  have hUD : U ⊆ closedBall 0 1 := ball_subset_closedBall
  have hCB : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  -- a uniform bound on the derivatives of `M`
  have hB : ∀ i ∈ Finset.range (k + 1), ∃ B : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖iteratedFDerivWithin ℝ i M (closedBall 0 1) z‖ ≤ B := by
    intro i hi
    have hik : (i : ℕ∞ω) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hM.continuousOn_iteratedFDerivWithin hik hCB)
    exact ⟨B.toNNReal, fun z hz => (hB z hz).trans (Real.le_coe_toNNReal B)⟩
  choose! Bf hBf using hB
  set B : ℝ≥0 := ∑ i ∈ Finset.range (k + 1), Bf i with hBdef
  have hBle : ∀ i ∈ Finset.range (k + 1), ∀ z ∈ U, ‖iteratedFDerivWithin ℝ i M U z‖ ≤ B := by
    intro i hi z hz
    have heq : iteratedFDerivWithin ℝ i M U z = iteratedFDerivWithin ℝ i M (closedBall 0 1) z := by
      have h := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := M) (n := i)
        (s := closedBall (0 : ℂ) 1) hUo hz
      rwa [Set.inter_eq_right.2 hUD] at h
    rw [heq]
    refine (hBf i hi z (hUD hz)).trans ?_
    have := Finset.single_le_sum (f := Bf) (fun _ _ => zero_le') hi
    exact_mod_cast this
  refine ⟨∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0) * B,
    fun f h hf hh => ?_⟩
  set S : ℝ≥0∞ := sobolevNorm k p U f with hS
  have hfm : ∀ m ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ m f) p μ ≤ S := by
    intro m hm
    exact Finset.single_le_sum (f := fun j => eLpNorm (iteratedFDeriv ℝ j f) p μ)
      (fun _ _ => zero_le') hm
  have hmeas : ∀ m ≤ k, AEStronglyMeasurable (iteratedFDeriv ℝ m f) μ := fun m hm =>
    ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hUo.uniqueDiffOn).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen m hUo hz).symm).aestronglyMeasurable
      measurableSet_ball
  -- the bound on each order
  have hj : ∀ j ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ j h) p μ ≤
      ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0) * B : ℝ≥0) : ℝ≥0∞) * S := by
    intro j hjk
    have hjk' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjk)
    have hpt : ∀ z ∈ U, ‖iteratedFDeriv ℝ j h z‖ ≤
        ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ≥0) * B : ℝ≥0) *
          ‖iteratedFDeriv ℝ (j - i) f z‖ := by
      intro z hz
      have hev : h =ᶠ[𝓝 z] fun y => M y (f y) := by
        filter_upwards [hUo.mem_nhds hz] with y hy using hh y hy
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen j hUo hz]
      refine (norm_iteratedFDerivWithin_clm_apply (hM.mono hUD) hf hUo.uniqueDiffOn hz
        (by exact_mod_cast hjk')).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : i ∈ Finset.range (k + 1) :=
        Finset.mem_range.2 (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          (Nat.lt_succ_of_le hjk'))
      rw [← iteratedFDerivWithin_of_isOpen (j - i) hUo hz]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBle i hi' z hz) (by positivity))
        (norm_nonneg _)
    calc eLpNorm (iteratedFDeriv ℝ j h) p μ
        ≤ eLpNorm (∑ i ∈ Finset.range (j + 1), fun z =>
            (((j.choose i : ℝ≥0) * B : ℝ≥0) : ℝ) * ‖iteratedFDeriv ℝ (j - i) f z‖) p μ := by
          refine eLpNorm_mono_ae (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball
            fun z hz => ?_)
          rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
          exact hpt z hz
      _ ≤ ∑ i ∈ Finset.range (j + 1), eLpNorm (fun z =>
            (((j.choose i : ℝ≥0) * B : ℝ≥0) : ℝ) * ‖iteratedFDeriv ℝ (j - i) f z‖) p μ := by
          refine eLpNorm_sum_le (fun i _ => ?_) hp
          exact ((hmeas (j - i) (le_trans (Nat.sub_le j i) hjk')).norm.const_mul _)
      _ ≤ ∑ i ∈ Finset.range (j + 1), (((j.choose i : ℝ≥0) * B : ℝ≥0) : ℝ≥0∞) * S := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (mul_eLpNorm_const_mul_norm_le p _ _).trans ?_
          gcongr
          exact hfm (j - i) (Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.sub_le j i) hjk')))
      _ = _ := by rw [← Finset.sum_mul]; push_cast; rfl
  calc sobolevNorm k p U h = ∑ j ∈ Finset.range (k + 1), eLpNorm (iteratedFDeriv ℝ j h) p μ := rfl
    _ ≤ ∑ j ∈ Finset.range (k + 1),
        ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0) * B : ℝ≥0) : ℝ≥0∞) * S :=
        Finset.sum_le_sum hj
    _ = _ := by rw [← Finset.sum_mul]; push_cast; rfl

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (M : ℂ → E →L[ℝ] F) (hM : ContDiffOn ℝ k M (closedBall 0 1)) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → E) (h : ℂ → F), ContDiffOn ℝ k f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h z = M z (f z)) →
      sobolevNorm k p (ball 0 1) h ≤ C * sobolevNorm k p (ball 0 1) f :=
  sobolevNorm_le_of_eq_clm_apply_aux k p hp M hM
