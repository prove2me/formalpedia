-- Prove2me | solution 1 for packing_card_bound_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:12.087617+00:00
-- url     : https://prove2.me/submissions/4118e726-33a6-4dff-92d5-9923a43d2d54

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_15.hex_9c.Thm_packing_halfBalls_pairwiseDisjoint
import Theorems.hex_45.hex_c1.Thm_packing_halfBalls_subset
import Theorems.hex_02.hex_d6.Thm_volume_disjoint_union_closedBalls
import Theorems.hex_0b.hex_06.Thm_euclideanBallVolumeConst_pos
import Theorems.hex_f0.hex_a3.Thm_volume_closedBall_eq_rpow

set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution
    {t : Finset (EuclideanSpace ℝ ι)} {R eps : ℝ}
    (hR : 0 ≤ R) (heps : 0 < eps)
    (hpacking : IsPacking t eps (euclideanBall R)) :
    (t.card : ℝ) ≤ ((R + eps / 2) / (eps / 2)) ^ Fintype.card ι := by
  -- The half-balls are pairwise disjoint
  have hpwd := packing_halfBalls_pairwiseDisjoint (le_of_lt heps) hpacking
  -- They are contained in the larger ball
  have hsub := packing_halfBalls_subset hpacking (le_refl _)
  -- Volume of union = sum of volumes
  have hvol_eq := volume_disjoint_union_closedBalls (le_of_lt heps) hpwd
  -- Volume of union ≤ volume of containing ball
  have hvol_le : MeasureTheory.volume (⋃ x ∈ t, Metric.closedBall x (eps / 2)) ≤
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + eps / 2)) :=
    MeasureTheory.measure_mono hsub
  -- Each ball has the same volume
  have heps_half_pos : 0 < eps / 2 := by linarith
  have heps_half_nonneg : 0 ≤ eps / 2 := le_of_lt heps_half_pos
  have hR_plus_pos : 0 ≤ R + eps / 2 := by linarith
  -- Volume of each small ball
  have hvol_small : ∀ x : EuclideanSpace ℝ ι, MeasureTheory.volume (Metric.closedBall x (eps / 2)) =
      ENNReal.ofReal ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) :=
    fun x => volume_closedBall_eq_rpow x (eps / 2) heps_half_nonneg
  -- Volume of large ball
  have hvol_large : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) (R + eps / 2)) =
      ENNReal.ofReal ((R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) :=
    volume_closedBall_eq_rpow 0 (R + eps / 2) hR_plus_pos
  -- Sum of small ball volumes
  have hvol_sum : ∑ x ∈ t, MeasureTheory.volume (Metric.closedBall x (eps / 2)) =
      t.card * ENNReal.ofReal ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) := by
    simp only [hvol_small]
    rw [sum_const]
    simp only [nsmul_eq_mul]
  -- Combine: t.card * vol_small ≤ vol_large
  rw [hvol_eq, hvol_sum] at hvol_le
  rw [hvol_large] at hvol_le
  -- Convert to real inequality
  have hconst_pos := euclideanBallVolumeConst_pos (Fintype.card ι)
  have hsmall_pos : 0 < (eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) :=
    mul_pos (pow_pos heps_half_pos _) hconst_pos
  have hlarge_pos : 0 < (R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) :=
    mul_pos (pow_pos (by linarith : 0 < R + eps / 2) _) hconst_pos
  have hlarge_nonneg : 0 ≤ (R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) :=
    le_of_lt hlarge_pos
  -- Use ENNReal.ofReal for the bound
  have h : t.card * ENNReal.ofReal ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) ≤
      ENNReal.ofReal ((R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) := hvol_le
  rw [← ENNReal.ofReal_natCast] at h
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  have h' := ENNReal.ofReal_le_ofReal_iff hlarge_nonneg |>.mp h
  -- Simplify: t.card * vol_small ≤ vol_large gives t.card ≤ vol_large / vol_small
  have hdiv : t.card * ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) ≤
      (R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) := h'
  have hcancel : (t.card : ℝ) ≤ (R + eps / 2) ^ Fintype.card ι / (eps / 2) ^ Fintype.card ι := by
    have hne : (eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) ≠ 0 :=
      ne_of_gt hsmall_pos
    have hsmall_nonneg : 0 ≤ (eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) :=
      le_of_lt hsmall_pos
    calc (t.card : ℝ)
      _ = t.card * ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) /
          ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) := by
        rw [mul_div_cancel_right₀ _ hne]
      _ ≤ (R + eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι) /
          ((eps / 2) ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) := by
        apply div_le_div_of_nonneg_right hdiv hsmall_nonneg
      _ = (R + eps / 2) ^ Fintype.card ι / (eps / 2) ^ Fintype.card ι := by
        rw [mul_div_mul_right _ _ (ne_of_gt hconst_pos)]
  have hdiv_eq : (R + eps / 2) ^ Fintype.card ι / (eps / 2) ^ Fintype.card ι =
      ((R + eps / 2) / (eps / 2)) ^ Fintype.card ι := by
    rw [← div_pow]
  rw [hdiv_eq] at hcancel
  exact hcancel
