-- Prove2me | solution 1 for DNNProj.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:10.878289+00:00
-- url     : https://prove2.me/submissions/275b83f8-8c75-4224-99c4-46f40314ca4b

import Mathlib
import Definitions.hex_bb.hex_18.Def_DNNProj_Basics
import Definitions.hex_85.hex_3a.Def_DNNProj_Problem9

open scoped RealInnerProductSpace
open DNNProj

variable {X W Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma tangent_bound {D : Set W} {h : W → ℝ} {u z : W}
    (hc : ConvexOn ℝ D h) (hd : DifferentiableAt ℝ h u) (hu : u ∈ D) (hz : z ∈ D) :
    ⟪gradient h u, z - u⟫ ≤ h z - h u := by
  let L : ℝ →ᵃ[ℝ] W := AffineMap.lineMap u z
  have hdL : HasDerivAt (h ∘ L) (fderiv ℝ h u (z - u)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 AffineMap.hasDerivAt_lineMap (by simp [L])
  have hsec := (hc.comp_affineMap L).le_slope_of_hasDerivAt
    (by simpa [L] using hu) (by simpa [L] using hz) zero_lt_one hdL
  simpa [L, slope_def_field, inner_gradient_left] using hsec

-- Only the starting point has to be interior; the other endpoint may be on the boundary.
private lemma strict_tangent_bound {D : Set W} {h : W → ℝ} {u z : W}
    (hc : ConvexOn ℝ D h) (hd : DifferentiableOn ℝ h (interior D))
    (hs : StrictConvexOn ℝ (interior D) h)
    (hu : u ∈ interior D) (hz : z ∈ D) (hne : u ≠ z) :
    ⟪gradient h u, z - u⟫ < h z - h u := by
  have hm : midpoint ℝ u z ∈ interior D :=
    hc.1.openSegment_interior_self_subset_interior hu hz (midpoint_mem_openSegment u z)
  have hne' : u ≠ midpoint ℝ u z := fun e => hne ((left_eq_midpoint_iff ℝ).mp e)
  have hp : 0 < (⅟2 : ℝ) := invOf_pos.mpr two_pos
  have hadd : (⅟2 : ℝ) + ⅟2 = 1 := by norm_num [invOf_eq_inv]
  have hm_le := hc.2 (interior_subset hu) hz hp.le hp.le hadd
  have hq_lt := hs.2 hu hm hne' hp hp hadd
  rw [← smul_add, ← midpoint_eq_smul_add, smul_eq_mul, smul_eq_mul] at hm_le hq_lt
  have hq := hc.1.midpoint_mem (interior_subset hu) (interior_subset hm)
  have ht := tangent_bound hc (hd.differentiableAt (isOpen_interior.mem_nhds hu))
    (interior_subset hu) hq
  rw [midpoint_sub_left, midpoint_sub_left, real_inner_smul_right, real_inner_smul_right] at ht
  simp only [invOf_eq_inv] at ht hm_le hq_lt
  linarith only [ht, hm_le, hq_lt]

theorem solution (P : LinConvexProblem X W Y) (hP : P.Standing) :
    ∀ x₁ ∈ P.solP, ∀ x₂ ∈ P.solP, P.F x₁ = P.F x₂ := by
  obtain ⟨_, hp, ⟨hc, hd, hs⟩, x, y, hx, ⟨v, hv, hstat⟩, hy⟩ := hP
  have hbase : P.theta x =
      ((P.h (P.F x) + ⟪P.c, x⟫ + (P.p x).toReal : ℝ) : EReal) := by
    rw [LinConvexProblem.theta, LinConvexProblem.hExt, if_pos (interior_subset hx),
      EReal.coe_add, EReal.coe_add, EReal.coe_toReal hv.1 hv.2.1]
  have common : ∀ z ∈ P.solP, P.F x = P.F z := by
    intro z hz
    have hopt := hz.2 x hy.1
    rw [hbase, LinConvexProblem.theta, LinConvexProblem.hExt] at hopt
    have hzD : P.F z ∈ P.domh := by
      by_contra hout
      rw [if_neg hout, EReal.top_add_coe, EReal.top_add_of_ne_bot (hp.1 z)] at hopt
      exact (EReal.coe_ne_top _) (top_le_iff.mp hopt)
    rw [if_pos hzD] at hopt
    have hupper := (add_le_add le_rfl (hv.2.2 z)).trans hopt
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hupper
    have hnormal := hy.2 (P.A z - P.b) hz.1
    rw [sub_sub_sub_cancel_right] at hnormal
    have hpair := congrArg (fun w : X => ⟪w, z - x⟫) hstat
    simp only [inner_add_left, LinearMap.adjoint_inner_left, map_sub, inner_zero_left] at hpair
    rw [inner_sub_right P.c] at hpair
    by_contra hne
    have hstrict := strict_tangent_bound hc hd hs hx hzD hne
    linarith only [hupper, hnormal, hpair, hstrict]
  intro x₁ h₁ x₂ h₂
  exact (common x₁ h₁).symm.trans (common x₂ h₂)
