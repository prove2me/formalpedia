-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalAffineCandidateC2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:49:08.444478+00:00
-- url     : https://prove2.me/submissions/fbdc4144-4862-4876-b52b-be79f2507b3f

import Theorems.hex_4c.hex_6f.Thm_Noba2018_Periodic_Bridges_derivAcrossPositiveBarrier
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (b k : ℝ) (hb : 0 < b) (W : ℝ → ℝ)
    (hW : ContinuousOn W (Ioi 0))
    (hD : ContinuousOn (deriv W) (Ioi 0))
    (hE : ContinuousOn (deriv (deriv W)) (Ioi 0))
    (hW1 : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hW2 : ∀ x > 0, HasDerivAt (deriv W) (deriv (deriv W) x) x)
    (hfit : k*deriv W b = 1) (hstationary : deriv (deriv W) b = 0) :
    ContDiffOn ℝ 2 (fun x : ℝ => if x ≤ b then k*W x else x-b+k*W b) (Ioi 0) := by
  let S := Ioi (0 : ℝ)
  let F (x : ℝ) := if x ≤ b then k*W x else x-b+k*W b
  let D (x : ℝ) := if x ≤ b then k*deriv W x else 1
  let E (x : ℝ) := if x ≤ b then k*deriv (deriv W) x else 0
  have glue (u v : ℝ → ℝ) (hu : ContinuousOn u S) (hv : ContinuousOn v S)
      (hm : u b = v b) : ContinuousOn (fun x => if x ≤ b then u x else v x) S := by
    refine ContinuousOn.if (fun x hx => ?_) (hu.mono inter_subset_left) (hv.mono inter_subset_left)
    have hF : x ∈ frontier (Iic b) := hx.2
    rw [frontier_Iic,mem_singleton_iff] at hF
    simpa [hF] using hm
  have hF : ContinuousOn F S := glue _ _ (continuousOn_const.mul hW)
    (((continuous_id.sub continuous_const).add continuous_const).continuousOn) (by simp)
  have hcD : ContinuousOn D S := glue _ _ (continuousOn_const.mul hD) continuousOn_const hfit
  have hcE : ContinuousOn E S := glue _ _ (continuousOn_const.mul hE) continuousOn_const
    (by rw [hstationary,mul_zero])
  have hdF (x : ℝ) (hx : 0 < x) (hxb : x ≠ b) : HasDerivAt F (D x) x := by
    rcases lt_or_gt_of_ne hxb with hl|hr
    · have h' := (hW1 x hx).const_mul k
      have he : F =ᶠ[𝓝 x] fun y => k*W y := by
        filter_upwards [Iio_mem_nhds hl] with y hy
        exact if_pos (show y ≤ b from hy.le)
      simpa [D,hl.le] using h'.congr_of_eventuallyEq he
    · have h' := ((hasDerivAt_id x).sub_const b).add_const (k*W b)
      have he : F =ᶠ[𝓝 x] fun y => y-b+k*W b := by
        filter_upwards [Ioi_mem_nhds hr] with y hy
        exact if_neg (show ¬y ≤ b from hy.not_ge)
      simpa [D,hr.not_ge] using h'.congr_of_eventuallyEq he
  have hdD (x : ℝ) (hx : 0 < x) (hxb : x ≠ b) : HasDerivAt D (E x) x := by
    rcases lt_or_gt_of_ne hxb with hl|hr
    · have h' := (hW2 x hx).const_mul k
      have he : D =ᶠ[𝓝 x] fun y => k*deriv W y := by
        filter_upwards [Iio_mem_nhds hl] with y hy
        exact if_pos (show y ≤ b from hy.le)
      simpa [E,hl.le] using h'.congr_of_eventuallyEq he
    · have he : D =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hr] with y hy
        exact if_neg (show ¬y ≤ b from hy.not_ge)
      simpa [E,hr.not_ge] using (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he
  have hDF := Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb F D hF hcD hdF
  have hDD := Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier b hb D E hcD hcE hdD
  have d1 : ContDiffOn ℝ 1 D S := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2
    refine ⟨fun x hx => (hDD x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.2 hcE).congr (fun x hx => (hDD x hx).deriv)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2
  refine ⟨fun x hx => (hDF x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact d1.congr (fun x hx => (hDF x hx).deriv)
