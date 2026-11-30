-- Prove2me | solution 1 for LeastSquares.linearCoveringNumber_eq_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:20.456157+00:00
-- url     : https://prove2.me/submissions/64e35e82-128a-4682-9c1e-42719e49192f

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_85.hex_7c.Thm_LeastSquares_dist_euclidean_eq_sqrt_n_mul_dist_empirical
import Theorems.hex_90.hex_30.Thm_LeastSquares_empiricalToEuclidean_image_eq
import Theorems.hex_16.hex_20.Thm_LeastSquares_isENet_empiricalToEuclidean_image
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ} :
    linearCoveringNumber n d s δ x =
    coveringNumber (s * Real.sqrt n) (euclideanLocalizedBall n d δ x) := by
  unfold linearCoveringNumber
  rw [← empiricalToEuclidean_image_eq hn x δ]
  -- We need to show the covering numbers are equal under the scaling bijection
  -- This requires showing that the bijection preserves covering structure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  apply le_antisymm
  · -- coveringNumber s (linearLocalizedBallImage) ≤ coveringNumber (s*√n) (image)
    -- If the RHS is ⊤, the inequality is trivial
    by_cases h : coveringNumber (s * Real.sqrt n) (empiricalToEuclidean n '' linearLocalizedBallImage n d δ x) = ⊤
    · simp [h]
    -- Otherwise, get a finite (s*√n)-net for the image
    push Not at h
    have hne : {m : WithTop ℕ | ∃ t : Finset (EuclideanSpace ℝ (Fin n)),
        IsENet t (s * Real.sqrt n) (empiricalToEuclidean n '' linearLocalizedBallImage n d δ x) ∧
        (t.card : WithTop ℕ) = m}.Nonempty := by
      by_contra hemp
      have : coveringNumber (s * Real.sqrt n) (empiricalToEuclidean n '' linearLocalizedBallImage n d δ x) = ⊤ := by
        unfold _root_.coveringNumber
        simp only [Set.not_nonempty_iff_eq_empty.mp hemp, WithTop.sInf_empty]
      exact h this
    have hmem := csInf_mem hne
    obtain ⟨t_euc, ht_net, ht_card⟩ := hmem
    -- Project back to EmpiricalSpace
    haveI : DecidableEq (EmpiricalSpace n) := Classical.decEq _
    let t_emp : Finset (EmpiricalSpace n) := t_euc.image (euclideanToEmpirical n)
    -- Show t_emp is an s-net for linearLocalizedBallImage
    have ht_emp_net : IsENet t_emp s (linearLocalizedBallImage n d δ x) := by
      intro y hy
      have hy' : empiricalToEuclidean n y ∈ empiricalToEuclidean n '' linearLocalizedBallImage n d δ x :=
        Set.mem_image_of_mem _ hy
      have hcover := ht_net hy'
      rw [Set.mem_iUnion₂] at hcover
      obtain ⟨z, hz_mem, hy_ball⟩ := hcover
      rw [Set.mem_iUnion₂]
      refine ⟨euclideanToEmpirical n z, Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall] at hy_ball ⊢
      -- dist y (euclideanToEmpirical n z) = (1/√n) * dist (empiricalToEuclidean n y) z
      have hdist : dist y (euclideanToEmpirical n z) =
          dist (empiricalToEuclidean n y) z / Real.sqrt n := by
        have h := dist_euclidean_eq_sqrt_n_mul_dist_empirical hn y (euclideanToEmpirical n z)
        simp only [empiricalToEuclidean_euclideanToEmpirical] at h
        rw [mul_comm] at h
        exact (eq_div_iff (ne_of_gt hsqrt_pos)).mpr h.symm
      rw [hdist]
      rw [div_le_iff₀' hsqrt_pos]
      rw [mul_comm]
      exact hy_ball
    calc coveringNumber s (linearLocalizedBallImage n d δ x)
        ≤ t_emp.card := coveringNumber_le_card ht_emp_net
      _ ≤ t_euc.card := by exact_mod_cast Finset.card_image_le
      _ = coveringNumber (s * Real.sqrt n) (empiricalToEuclidean n '' linearLocalizedBallImage n d δ x) := ht_card
  · -- coveringNumber (s*√n) (image) ≤ coveringNumber s (linearLocalizedBallImage)
    by_cases h : coveringNumber s (linearLocalizedBallImage n d δ x) = ⊤
    · simp [h]
    push Not at h
    have hne : {m : WithTop ℕ | ∃ t : Finset (EmpiricalSpace n),
        IsENet t s (linearLocalizedBallImage n d δ x) ∧ (t.card : WithTop ℕ) = m}.Nonempty := by
      by_contra hemp
      have : coveringNumber s (linearLocalizedBallImage n d δ x) = ⊤ := by
        unfold _root_.coveringNumber
        simp only [Set.not_nonempty_iff_eq_empty.mp hemp, WithTop.sInf_empty]
      exact h this
    have hmem := csInf_mem hne
    obtain ⟨t_emp, ht_net, ht_card⟩ := hmem
    -- Map to EuclideanSpace
    let t_euc : Finset (EuclideanSpace ℝ (Fin n)) := t_emp.image (empiricalToEuclidean n)
    -- Show t_euc is an (s*√n)-net for the image
    have ht_euc_net := isENet_empiricalToEuclidean_image hn ht_net
    calc coveringNumber (s * Real.sqrt n) (empiricalToEuclidean n '' linearLocalizedBallImage n d δ x)
        ≤ t_euc.card := coveringNumber_le_card ht_euc_net
      _ ≤ t_emp.card := by exact_mod_cast Finset.card_image_le
      _ = coveringNumber s (linearLocalizedBallImage n d δ x) := ht_card
end LeastSquares
