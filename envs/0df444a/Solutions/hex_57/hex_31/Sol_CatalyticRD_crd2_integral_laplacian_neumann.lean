-- Prove2me | solution 1 for CatalyticRD.crd2_integral_laplacian_neumann
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-01T14:46:44.466312+00:00
-- url     : https://prove2.me/submissions/a802d25a-0d3a-4ff0-bc0f-27e51b2665e9

import Mathlib
import Definitions.hex_da.hex_97.Def_CatalyticRD_Setup

open MeasureTheory Set Filter Topology Laplacian

namespace CRDDivergence

open Laplacian InnerProductSpace
open scoped ContDiff

section Geometry

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma phi_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure Ω) : φ y ≤ 0 := by
  have hcl : IsClosed {x | φ x ≤ 0} := isClosed_le hΩ.smooth.continuous continuous_const
  have hsub : Ω ⊆ {x | φ x ≤ 0} := by
    intro x hx
    rw [hΩ.eq_sublevel] at hx
    exact le_of_lt (show φ x < 0 from hx)
  exact closure_minimal hsub hcl hy

lemma phi_eq_zero (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) : φ x₀ = 0 := by
  have h1 := phi_nonpos hΩ hx₀
  have h2 : ¬ φ x₀ < 0 := by
    intro h
    apply hx₀'
    rw [hΩ.eq_sublevel]
    exact h
  linarith [not_lt.1 h2]

lemma fderiv_gradient_self (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x₀ (gradient φ x₀) = ‖gradient φ x₀‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [gradient]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma inward_cone (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) :
    -(gradient φ x₀) ∈ posTangentConeAt (closure Ω) x₀ := by
  set v := gradient φ x₀ with hvdef
  have hφ0 := phi_eq_zero hΩ hx₀ hx₀'
  have hv : v ≠ 0 := hΩ.gradient_ne_zero x₀ hφ0
  have hdiff : DifferentiableAt ℝ φ x₀ := hΩ.smooth.differentiable (by simp) x₀
  have hψ : HasDerivAt (fun t : ℝ => φ (x₀ + t • (-v))) (fderiv ℝ φ x₀ (-v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
    have hd' : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ => x₀ + t • (-v)) 0) := by
      simp only [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hpath
  have hval : fderiv ℝ φ x₀ (-v) = -‖v‖ ^ 2 := by
    rw [map_neg, hvdef, fderiv_gradient_self]
  have hneg : fderiv ℝ φ x₀ (-v) < 0 := by
    rw [hval]
    have := norm_pos_iff.2 hv
    nlinarith
  have hslope := hψ.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hneg)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
    smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  apply subset_closure
  rw [hΩ.eq_sublevel]
  show φ (x₀ + t • -v) < 0
  by_contra h
  push Not at h
  have := mul_nonneg (inv_nonneg.2 htpos'.le) h
  linarith

lemma boundary_deriv_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω)
    (hg : HasFDerivWithinAt g L (closure Ω) x₀) (hmin : ∀ y ∈ closure Ω, g x₀ ≤ g y) :
    L (gradient φ x₀) ≤ 0 := by
  have hm : IsLocalMinOn g (closure Ω) x₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hg (inward_cone hΩ hx₀ hx₀')
  rw [map_neg] at this
  linarith

end Geometry

lemma contDiffAt_two_of_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 φ x :=
  (contDiff_infty.1 h 2).contDiffAt

/-- The closure of a smooth bounded domain is a set of unique differentiability. -/
theorem uniqueDiffOn_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hin : x ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure)
  have hφ0 := phi_eq_zero hΩ hx hin
  have hdiff : DifferentiableAt ℝ φ x := hΩ.smooth.differentiable (by simp) x
  -- every direction that strictly decreases `φ` is tangent
  have hcone : ∀ v, fderiv ℝ φ x v < 0 → v ∈ tangentConeAt ℝ (closure Ω) x := by
    intro v hv
    have hpath : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
      have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hd' : HasFDerivAt φ (fderiv ℝ φ x) ((fun t : ℝ => x + t • v) 0) := by
        simp only [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) hp
    have hev := hpath.tendsto_slope_zero_right (Iio_mem_nhds hv)
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := fun t => t)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
      smul_eq_mul] at ht
    have htpos' : (0 : ℝ) < t := htpos
    apply subset_closure
    rw [hΩ.eq_sublevel]
    show φ (x + t • v) < 0
    by_contra h
    push Not at h
    have := mul_nonneg (inv_nonneg.2 htpos'.le) h
    linarith
  set g := gradient φ x with hg
  have hg0 : g ≠ 0 := hΩ.gradient_ne_zero x hφ0
  have hgg : 0 < fderiv ℝ φ x g := by
    rw [hg, fderiv_gradient_self]
    exact pow_pos (norm_pos_iff.2 hg0) 2
  refine ⟨?_, subset_closure hx⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    set k := (|fderiv ℝ φ x w| + 1) / fderiv ℝ φ x g with hk
    have hkg : k * fderiv ℝ φ x g = |fderiv ℝ φ x w| + 1 := by
      rw [hk]; field_simp
    have h1 : w - k • g ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_sub, map_smul, smul_eq_mul, hkg]
      linarith [le_abs_self (fderiv ℝ φ x w)]
    have h2 : -(k • g) ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_neg, map_smul, smul_eq_mul, hkg]
      linarith [abs_nonneg (fderiv ℝ φ x w)]
    have h3 : w = (w - k • g) - -(k • g) := by abel
    rw [h3]
    exact Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
  rw [htop]
  exact dense_univ

/-- The integral of a directional derivative of a compactly supported `C¹` function vanishes. -/
lemma integral_fderiv_apply_eq_zero {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, fderiv ℝ w x v = 0 := by
  have hcd : Continuous fun x => fderiv ℝ w x v :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hid : Integrable fun x => fderiv ℝ w x v :=
    hcd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hiw : Integrable w := hw.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (f := fun _ => (1 : ℝ)) (g := w) (v := v)
    (by simp) (by simpa using hid) (by simpa using hiw)
    (fun x _ => differentiableAt_const _) (fun x _ => (hw.differentiable (by norm_num)) x)
  simpa using h

/-- The distance to the complement is controlled by the defining function. -/
lemma exists_infDist_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, Metric.infDist x Ωᶜ ≤ C * (-φ x) := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hneg : ∀ x ∈ Ω, 0 < -φ x := by
    intro x hx
    rw [hΩ.eq_sublevel] at hx
    have : φ x < 0 := hx
    linarith
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω ∩ Ω, Metric.infDist x Ωᶜ ≤ C * (-φ x) by
    obtain ⟨C, hC, H⟩ := h
    exact ⟨C, hC, fun x hx => H x ⟨subset_closure hx, hx⟩⟩
  refine hcl.induction_on (p := fun s => ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ s ∩ Ω, Metric.infDist x Ωᶜ ≤ C * (-φ x)) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, H⟩
    exact ⟨C, hC, fun x hx => H x ⟨hst hx.1, hx.2⟩⟩
  · rintro s t ⟨C, hC, H⟩ ⟨C', hC', H'⟩
    refine ⟨max C C', hC.trans (le_max_left _ _), fun x hx => ?_⟩
    have h0 := (hneg x hx.2).le
    rcases hx.1 with h | h
    · exact (H x ⟨h, hx.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (H' x ⟨h, hx.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  intro z hz
  by_cases hin : z ∈ Ω
  · -- interior points: both sides are bounded, the right side away from zero
    set m := -φ z with hm
    have hm0 : 0 < m := hneg z hin
    set D := Metric.infDist z Ωᶜ with hD
    have hD0 : 0 ≤ D := Metric.infDist_nonneg
    refine ⟨{x | m / 2 < -φ x ∧ Metric.infDist x Ωᶜ < D + 1}, mem_nhdsWithin_of_mem_nhds ?_,
      (D + 1) / (m / 2), by positivity, ?_⟩
    · have h1 : ∀ᶠ x in 𝓝 z, m / 2 < -φ x :=
        (continuous_neg.comp hΩ.smooth.continuous).continuousAt.eventually
          (lt_mem_nhds (show m / 2 < -φ z by linarith))
      have h2 : ∀ᶠ x in 𝓝 z, Metric.infDist x Ωᶜ < D + 1 :=
        (Metric.continuous_infDist_pt Ωᶜ).continuousAt.eventually (gt_mem_nhds (by linarith))
      exact h1.and h2
    · rintro x ⟨⟨hx1, hx2⟩, _⟩
      have h3 : (D + 1) / (m / 2) * (m / 2) ≤ (D + 1) / (m / 2) * (-φ x) :=
        mul_le_mul_of_nonneg_left hx1.le (by positivity)
      have h4 : (D + 1) / (m / 2) * (m / 2) = D + 1 := by field_simp
      linarith
  · -- boundary points: move in the direction of the gradient until `φ` becomes nonnegative
    have hφ0 := phi_eq_zero hΩ hz hin
    set g := gradient φ z with hg
    have hg0 : 0 < ‖g‖ := norm_pos_iff.2 (hΩ.gradient_ne_zero z hφ0)
    have hgg : fderiv ℝ φ z g = ‖g‖ ^ 2 := by rw [hg, fderiv_gradient_self]
    have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ z) z :=
      (contDiffAt_two_of_smooth hΩ.smooth z).hasStrictFDerivAt (by norm_num)
    have hlo := hstrict.isLittleO.def (show (0 : ℝ) < ‖g‖ / 2 by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hlo
    have hnear : ∀ᶠ x in 𝓝 z, dist x z < δ / 2 ∧ -φ x < δ * ‖g‖ / 4 := by
      have h1 : ∀ᶠ x in 𝓝 z, dist x z < δ / 2 :=
        Metric.ball_mem_nhds z (by positivity : (0 : ℝ) < δ / 2)
      have h2 : -φ z < δ * ‖g‖ / 4 := by
        rw [hφ0, neg_zero]
        positivity
      exact h1.and ((continuous_neg.comp hΩ.smooth.continuous).continuousAt.eventually
        (gt_mem_nhds h2))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hnear, 2 / ‖g‖, by positivity, ?_⟩
    rintro x ⟨⟨hx1, hx2⟩, hxΩ⟩
    have hx0 := hneg x hxΩ
    set s := 2 * (-φ x) / ‖g‖ ^ 2 with hs
    have hs0 : 0 < s := by positivity
    have hsg : ‖s • g‖ = 2 / ‖g‖ * (-φ x) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs]
      field_simp
    have hsmall : ‖s • g‖ < δ / 2 := by
      rw [hsg]
      have h1 : 2 / ‖g‖ * (-φ x) < 2 / ‖g‖ * (δ * ‖g‖ / 4) :=
        mul_lt_mul_of_pos_left hx2 (by positivity)
      have h2 : 2 / ‖g‖ * (δ * ‖g‖ / 4) = δ / 2 := by field_simp; norm_num
      linarith
    have hmem : (x + s • g, x) ∈ Metric.ball (z, z) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by linarith⟩
      have h1 := dist_triangle (x + s • g) x z
      have h2 : dist (x + s • g) x = ‖s • g‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      show dist (x + s • g) z < δ
      linarith
    have hest := hball _ hmem
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul, hgg, Real.norm_eq_abs] at hest
    have h3 := (abs_le.1 hest).1
    have h4 : ‖g‖ / 2 * ‖s • g‖ = s * ‖g‖ ^ 2 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]; ring
    have h5 : s * ‖g‖ ^ 2 = 2 * (-φ x) := by rw [hs]; field_simp
    have hout : x + s • g ∈ Ωᶜ := by
      intro hcon
      have := hneg _ hcon
      rw [h4] at h3
      linarith
    refine (Metric.infDist_le_dist_of_mem hout).trans ?_
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hsg]

/-- A function that is `C¹` up to the boundary and vanishes there is bounded by a multiple of
the defining function. -/
lemma exists_abs_le_of_frontier_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hne : Ωᶜ.Nonempty) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 1 g (closure Ω))
    (hg0 : ∀ x ∈ frontier Ω, g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, |g x| ≤ C * (-φ x) := by
  obtain ⟨C, hC, hdist⟩ := exists_infDist_le hΩ
  obtain ⟨L, hL⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (hg.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
  refine ⟨|L| * C, by positivity, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := hΩ.isOpen.isClosed_compl.exists_infDist_eq_dist hne x
  set r := Metric.infDist x Ωᶜ with hr
  have hr0 : r ≠ 0 := by
    rw [hxz]
    intro h0
    rw [dist_eq_zero] at h0
    exact hz (h0 ▸ hx)
  have hsub : Metric.closedBall x r ⊆ closure Ω := by
    rw [← closure_ball x hr0]
    refine closure_mono fun y hy => ?_
    by_contra hcon
    have h1 : r ≤ dist x y := Metric.infDist_le_dist_of_mem hcon
    rw [Metric.mem_ball, dist_comm] at hy
    linarith
  have hzball : z ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_comm, hxz]
  have hzf : z ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hsub hzball, hz⟩
  have hmv := (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := g) (f' := fderivWithin ℝ g (closure Ω)) (C := |L|)
    (fun y hy => (((hg y (hsub hy)).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt).mono hsub)
    (fun y hy => (hL y (hsub hy)).trans (le_abs_self L)) hzball
    (Metric.mem_closedBall_self Metric.infDist_nonneg)
  rw [hg0 z hzf, sub_zero, Real.norm_eq_abs, ← dist_eq_norm, ← hxz] at hmv
  have h2 := mul_le_mul_of_nonneg_left (hdist x hx) (abs_nonneg L)
  linarith

/-- The derivative of the smooth transition function is bounded and vanishes beyond one. -/
lemma exists_bound_deriv_smoothTransition :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |deriv Real.smoothTransition x| ≤ B) ∧
      ∀ x, 1 < x → deriv Real.smoothTransition x = 0 := by
  have hright : ∀ x, 1 < x → deriv Real.smoothTransition x = 0 := by
    intro x hx
    have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [h.deriv_eq, deriv_const]
  have hleft : ∀ x, x < 0 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [h.deriv_eq, deriv_const]
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|B|, abs_nonneg _, fun x => ?_, hright⟩
  rcases lt_or_ge x 0 with h | h
  · rw [hleft x h, abs_zero]; exact abs_nonneg _
  rcases lt_or_ge 1 x with h' | h'
  · rw [hright x h', abs_zero]; exact abs_nonneg _
  · exact (hB x ⟨h, h'⟩).trans (le_abs_self B)

/-- The cutoff at depth `1 / N` below the boundary. -/
noncomputable def cutoff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (2 * N * (-φ x) - 1)

section Cutoff

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma cutoff_hasFDerivAt (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (cutoff φ N)
      ((deriv Real.smoothTransition (2 * N * (-φ x) - 1) * (-(2 * N))) • fderiv ℝ φ x) x := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hΩ.smooth.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => 2 * N * (-φ y) - 1) ((-(2 * N)) • fderiv ℝ φ x) x := by
    refine ((h1.neg.const_mul (2 * N)).sub_const 1).congr_fderiv ?_
    rw [smul_neg, neg_smul]
  have h3 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 * N * (-φ x) - 1)) (2 * N * (-φ x) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  refine (h3.comp_hasFDerivAt x h2).congr_fderiv ?_
  rw [smul_smul]

lemma cutoff_contDiff (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (N : ℝ) :
    ContDiff ℝ 1 (cutoff φ N) := by
  have h1 : ContDiff ℝ 1 φ := contDiff_infty.1 hΩ.smooth 1
  exact (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.mul h1.neg).sub contDiff_const)

/-- The cutoff vanishes near every point outside the domain. -/
lemma cutoff_eventually_zero (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {N : ℝ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω) : ∀ᶠ y in 𝓝 x, cutoff φ N y = 0 := by
  have h0 : 0 ≤ φ x := by
    by_contra h
    push Not at h
    exact hx (by rw [hΩ.eq_sublevel]; exact h)
  have h1 : ∀ᶠ y in 𝓝 x, -(1 / (2 * N)) < φ y := by
    refine hΩ.smooth.continuous.continuousAt.eventually (lt_mem_nhds ?_)
    have : 0 < 1 / (2 * N) := by positivity
    linarith
  filter_upwards [h1] with y hy
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 2 * N * (-φ y) ≤ 2 * N * (1 / (2 * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 2 * N * (1 / (2 * N)) = 1 := by field_simp
  linarith

end Cutoff

/-- The divergence theorem for Neumann functions in positive dimension. -/
theorem integral_laplacian_eq_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hne : Ωᶜ.Nonempty) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hN : CatalyticRD.NeumannBC Ω φ u) : ∫ x in Ω, Δ u x = 0 := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have huniq := uniqueDiffOn_closure hΩ
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with he
  have hnhds : ∀ x ∈ Ω, closure Ω ∈ 𝓝 x := fun x hx =>
    mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
  -- the conormal derivative is controlled by `φ`
  have hDu : ContDiffOn ℝ 1 (fderivWithin ℝ u (closure Ω)) (closure Ω) :=
    hu.fderivWithin huniq (by norm_num)
  have hgrad : ContDiff ℝ 1 (gradient φ) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
      (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp h1
  obtain ⟨C, hC, hgC⟩ := exists_abs_le_of_frontier_zero hΩ hne
    (hDu.clm_apply hgrad.contDiffOn) hN
  have hgC' : ∀ x ∈ Ω, |fderiv ℝ u x (gradient φ x)| ≤ C * (-φ x) := by
    intro x hx
    have := hgC x hx
    rwa [fderivWithin_of_mem_nhds (hnhds x hx)] at this
  -- the Hessian is bounded
  have hDuΩ : ContDiffOn ℝ 1 (fderiv ℝ u) Ω :=
    (hu.mono subset_closure).fderiv_of_isOpen hΩ.isOpen (by norm_num)
  obtain ⟨H, hH⟩ := hcl.exists_bound_of_continuousOn
    (hDu.continuousOn_fderivWithin huniq le_rfl)
  have hH' : ∀ x ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ |H| := by
    intro x hx
    have h1 : fderiv ℝ u =ᶠ[𝓝 x] fderivWithin ℝ u (closure Ω) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [fderivWithin_of_mem_nhds (hnhds y hy)]
    rw [h1.fderiv_eq, ← fderivWithin_of_mem_nhds (hnhds x hx)]
    exact (hH x (subset_closure hx)).trans (le_abs_self H)
  have hlap : ∀ x, Δ u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (e i) (e i) := by
    intro x
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_two_apply, he]
  have hlapbd : ∀ x ∈ Ω, |Δ u x| ≤ n * |H| := by
    intro x hx
    rw [hlap]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ, |fderiv ℝ (fderiv ℝ u) x (e i) (e i)| ≤ |H| := by
      intro i _
      have h2 := (fderiv ℝ (fderiv ℝ u) x).le_opNorm₂ (e i) (e i)
      rw [e.norm_eq_one, mul_one, mul_one] at h2
      exact h2.trans (hH' x hx)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    simp
  obtain ⟨B, hB0, hB, hBz⟩ := exists_bound_deriv_smoothTransition
  -- the truncated fields
  set w : ℝ → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n) → ℝ := fun N i x => cutoff φ N x * fderiv ℝ u x (e i) with hw
  have hwzero : ∀ N > 0, ∀ i, ∀ x ∉ Ω, w N i =ᶠ[𝓝 x] fun _ => 0 := by
    intro N hN0 i x hx
    filter_upwards [cutoff_eventually_zero hΩ hN0 hx] with y hy
    simp [hw, hy]
  have hwC : ∀ N > 0, ∀ i, ContDiff ℝ 1 (w N i) := by
    intro N hN0 i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (cutoff_contDiff hΩ N).contDiffAt.mul
        ((hDuΩ.contDiffAt (hΩ.isOpen.mem_nhds hx)).clm_apply contDiffAt_const)
    · exact contDiffAt_const.congr_of_eventuallyEq (hwzero N hN0 i x hx)
  have hwsupp : ∀ N > 0, ∀ i, HasCompactSupport (w N i) := by
    intro N hN0 i
    refine HasCompactSupport.intro hcl fun x hx => ?_
    exact (hwzero N hN0 i x fun h => hx (subset_closure h)).eq_of_nhds
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x => ∑ i, fderiv ℝ (w N i) x (e i) with hF
  have hFcont : ∀ N > 0, Continuous (F N) := fun N hN0 =>
    continuous_finsetSum _ fun i _ =>
      ((hwC N hN0 i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFint : ∀ N > 0, ∫ x in Ω, F N x = 0 := by
    intro N hN0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [hF]
      simp only
      rw [integral_finsetSum]
      · exact Finset.sum_eq_zero fun i _ =>
          integral_fderiv_apply_eq_zero (hwC N hN0 i) (hwsupp N hN0 i) (e i)
      · intro i _
        exact (((hwC N hN0 i).continuous_fderiv (by norm_num)).clm_apply
          continuous_const).integrable_of_hasCompactSupport ((hwsupp N hN0 i).fderiv_apply ℝ (e i))
    · intro x hx
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(hwzero N hN0 i x hx).fderiv_eq]
      simp
  -- the divergence of the truncated field
  have hFformula : ∀ N > 0, ∀ x ∈ Ω, F N x = cutoff φ N x * Δ u x +
      deriv Real.smoothTransition (2 * N * (-φ x) - 1) * (-(2 * N)) *
        fderiv ℝ u x (gradient φ x) := by
    intro N hN0 x hx
    have hd2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
      ((hDuΩ.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    have hterm : ∀ i, fderiv ℝ (w N i) x (e i) =
        cutoff φ N x * fderiv ℝ (fderiv ℝ u) x (e i) (e i) +
          deriv Real.smoothTransition (2 * N * (-φ x) - 1) * (-(2 * N)) *
            (fderiv ℝ φ x (e i) * fderiv ℝ u x (e i)) := by
      intro i
      have h1 : HasFDerivAt (fun y => fderiv ℝ u y (e i))
          ((fderiv ℝ (fderiv ℝ u) x).flip (e i)) x := by
        refine (hd2.clm_apply (hasFDerivAt_const (e i) x)).congr_fderiv ?_
        ext v
        simp
      have h2 := ((cutoff_hasFDerivAt hΩ N x).mul h1).fderiv
      have h3 : fderiv ℝ (w N i) x = _ := h2
      rw [h3]
      simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      ring
    have hsum : ∑ i, fderiv ℝ φ x (e i) * fderiv ℝ u x (e i) = fderiv ℝ u x (gradient φ x) := by
      have h1 : ∀ i, fderiv ℝ φ x (e i) = inner ℝ (e i) (gradient φ x) := fun i => by
        rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      conv_rhs => rw [← e.sum_repr' (gradient φ x)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, h1]
    rw [hF]
    simp only [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hlap]
  -- a uniform bound
  have hFbound : ∀ N > 0, ∀ x ∈ Ω, ‖F N x‖ ≤ n * |H| + 2 * B * C := by
    intro N hN0 x hx
    have hφx : 0 < -φ x := by
      have h := hx
      rw [hΩ.eq_sublevel] at h
      have : φ x < 0 := h
      linarith
    rw [hFformula N hN0 x hx, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      have h1 : |cutoff φ N x| ≤ 1 := by
        rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc |cutoff φ N x| * |Δ u x| ≤ 1 * (n * |H|) :=
            mul_le_mul h1 (hlapbd x hx) (abs_nonneg _) zero_le_one
        _ = n * |H| := one_mul _
    · rcases lt_or_ge 1 (2 * N * (-φ x) - 1) with h | h
      · rw [hBz _ h]
        simp only [zero_mul, abs_zero]
        positivity
      · have h1 : N * (-φ x) ≤ 1 := by linarith
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * N)]
        calc |deriv Real.smoothTransition (2 * N * (-φ x) - 1)| * (2 * N) *
              |fderiv ℝ u x (gradient φ x)| ≤ B * (2 * N) * (C * (-φ x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hB _) (by positivity)) (hgC' x hx)
                (abs_nonneg _) (by positivity)
          _ = 2 * B * C * (N * (-φ x)) := by ring
          _ ≤ 2 * B * C * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * B * C := mul_one _
  -- pointwise convergence
  have hFlim : ∀ x ∈ Ω, Tendsto (fun k : ℕ => F ((k : ℝ) + 1) x) atTop (𝓝 (Δ u x)) := by
    intro x hx
    have hφx : 0 < -φ x := by
      have h := hx
      rw [hΩ.eq_sublevel] at h
      have : φ x < 0 := h
      linarith
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / (-φ x))
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk' : (K : ℝ) ≤ k := Nat.cast_le.2 hk
    have h1 : 2 / (-φ x) < (k : ℝ) + 1 := by linarith
    have h2 : 2 < ((k : ℝ) + 1) * (-φ x) := (div_lt_iff₀ hφx).1 h1
    have h3 : 1 < 2 * ((k : ℝ) + 1) * (-φ x) - 1 := by linarith
    rw [hFformula _ (by positivity) x hx, hBz _ h3, cutoff,
      Real.smoothTransition.one_of_one_le h3.le]
    ring
  have hlimit := tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω)
    (F := fun k : ℕ => F ((k : ℝ) + 1)) (f := fun x => Δ u x)
    (fun _ => n * |H| + 2 * B * C)
    (fun k => (hFcont _ (by positivity)).aestronglyMeasurable)
    (integrableOn_const hΩ.isBounded.measure_lt_top.ne)
    (fun k => ae_restrict_of_forall_mem hmeas (hFbound _ (by positivity)))
    (ae_restrict_of_forall_mem hmeas hFlim)
  have hz : (fun k : ℕ => ∫ x in Ω, F ((k : ℝ) + 1) x) = fun _ => 0 :=
    funext fun k => hFint _ (by positivity)
  rw [hz] at hlimit
  exact (tendsto_nhds_unique hlimit tendsto_const_nhds)

end CRDDivergence

theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hN : CatalyticRD.NeumannBC Ω φ u) : ∫ x in Ω, Δ u x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ x, Δ u x = 0 := fun x => by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin 0) ℝ)]
      simp
    simp [h0]
  · refine CRDDivergence.integral_laplacian_eq_zero hΩ ?_ hu hN
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hcon
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hbd := hΩ.isBounded
    rw [hcon] at hbd
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hbd
