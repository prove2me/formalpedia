-- Prove2me | solution 1 for norm_sub_compress_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:06.019201+00:00
-- url     : https://prove2.me/submissions/aa8930d5-a8f5-4649-8412-26728d9d44df

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b5.hex_9e.Thm_norm_inner_sq_le_of_isPositive
public import Theorems.hex_11.hex_46.Thm_le_sqrt_of_pow_four_le
public import Theorems.hex_6d.hex_8b.Thm_re_inner_le_norm_mul_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution [CompleteSpace E] {A : E →L[ℂ] E} (hA : A.IsPositive)
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ y ∈ Kᗮ, RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2) :
    ‖A - K.starProjection * A * K.starProjection‖ ≤ 2 * Real.sqrt (ε * ‖A‖) := by
  set P := K.starProjection with hP
  set s := Real.sqrt (ε * ‖A‖) with hs
  have hsx : ∀ x : E, Real.sqrt (ε * ‖A‖ * ‖x‖ ^ 2) = s * ‖x‖ := fun x => by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hs1 : ∀ x, ‖A x - P (A x)‖ ≤ s * ‖x‖ := by
    intro x
    set w := A x - P (A x) with hw
    have hwK : w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
    have hww : ⟪w, w⟫_ℂ = ⟪w, A x⟫_ℂ := by
      conv_lhs => rw [hw]
      rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hwK,
        sub_zero]
    have h1 := norm_inner_sq_le_of_isPositive hA w x
    rw [← hww, inner_self_eq_norm_sq_to_K] at h1
    replace h1 : ‖w‖ ^ 4 ≤ RCLike.re ⟪w, A w⟫_ℂ * RCLike.re ⟪x, A x⟫_ℂ := by
      convert h1 using 1; simp [norm_pow]; ring
    rw [← hsx]
    refine le_sqrt_of_pow_four_le (norm_nonneg _) (h1.trans ?_)
    calc RCLike.re ⟪w, A w⟫_ℂ * RCLike.re ⟪x, A x⟫_ℂ ≤ (ε * ‖w‖ ^ 2) * (‖A‖ * ‖x‖ ^ 2) :=
          mul_le_mul (htail w hwK) (re_inner_le_norm_mul_sq A x)
            (hA.re_inner_nonneg_right x) (by positivity)
      _ = ‖w‖ ^ 2 * (ε * ‖A‖ * ‖x‖ ^ 2) := by ring
  have hs2 : ∀ u ∈ Kᗮ, ‖A u‖ ≤ s * ‖u‖ := by
    intro u hu
    have h1 := norm_inner_sq_le_of_isPositive hA (A u) u
    rw [inner_self_eq_norm_sq_to_K] at h1
    replace h1 : ‖A u‖ ^ 4 ≤ RCLike.re ⟪A u, A (A u)⟫_ℂ * RCLike.re ⟪u, A u⟫_ℂ := by
      convert h1 using 1; simp [norm_pow]; ring
    rw [← hsx]
    refine le_sqrt_of_pow_four_le (norm_nonneg _) (h1.trans ?_)
    calc RCLike.re ⟪A u, A (A u)⟫_ℂ * RCLike.re ⟪u, A u⟫_ℂ ≤
          (‖A‖ * ‖A u‖ ^ 2) * (ε * ‖u‖ ^ 2) :=
          mul_le_mul (re_inner_le_norm_mul_sq A (A u)) (htail u hu)
            (hA.re_inner_nonneg_right u) (by positivity)
      _ = ‖A u‖ ^ 2 * (ε * ‖A‖ * ‖u‖ ^ 2) := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hdecomp : (A - P * A * P) x = (A x - P (A x)) + P (A (x - P x)) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub]
    abel
  rw [hdecomp]
  have hu : x - P x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have hux : ‖x - P x‖ ≤ ‖x‖ := by
    have := K.starProjection_orthogonal ▸ Submodule.norm_starProjection_apply_le Kᗮ x
    simpa using this
  calc ‖(A x - P (A x)) + P (A (x - P x))‖ ≤ ‖A x - P (A x)‖ + ‖P (A (x - P x))‖ :=
        norm_add_le _ _
    _ ≤ s * ‖x‖ + ‖A (x - P x)‖ := add_le_add (hs1 x) (K.norm_starProjection_apply_le _)
    _ ≤ s * ‖x‖ + s * ‖x - P x‖ := by gcongr; exact hs2 _ hu
    _ ≤ s * ‖x‖ + s * ‖x‖ := by gcongr
    _ = 2 * s * ‖x‖ := by ring
