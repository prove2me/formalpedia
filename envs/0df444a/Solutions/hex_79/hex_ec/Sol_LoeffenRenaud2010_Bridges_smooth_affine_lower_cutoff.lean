-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.smooth_affine_lower_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:26:09.949072+00:00
-- url     : https://prove2.me/submissions/f137e6bf-e441-412f-80a4-419af98217e4

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (S K η : ℝ) (hη : 0 < η)
    (hC2 : ContDiffOn ℝ 2 w (Ioi (-η)))
    (hA : ∀ x, S+K*x ≤ w x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ x ≤ -(3*η/4), f x = S+K*x) ∧
      (∀ x ≥ -(η/2), f x = w x) ∧
      ∀ x, S+K*x ≤ f x ∧ f x ≤ w x := by
  let A := fun x => S+K*x
  let T := fun x : ℝ => (x+3*η/4)/(η/4)
  let c := Real.smoothTransition ∘ T
  let f := fun x => A x+c x*(w x-A x)
  have hc : ContDiff ℝ 2 c := Real.smoothTransition.contDiff.comp (by unfold T; fun_prop)
  have hAc : ContDiff ℝ 2 A := by unfold A; fun_prop
  have h0 (x : ℝ) (hx : x ≤ -(3*η/4)) : c x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h1 (x : ℝ) (hx : -(η/2) ≤ x) : c x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have f0 (x : ℝ) (hx : x ≤ -(3*η/4)) : f x = A x := by simp [f,h0 x hx]
  have f1 (x : ℝ) (hx : -(η/2) ≤ x) : f x = w x := by
    dsimp [f]
    rw [h1 x hx]
    ring
  refine ⟨f, ?_,f0,f1,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : -η < x
    · have hW := hC2.contDiffAt (Ioi_mem_nhds hx)
      exact hAc.contDiffAt.add (hc.contDiffAt.mul (hW.sub hAc.contDiffAt))
    · have hlt : x < -(3*η/4) := by linarith
      exact hAc.contDiffAt.congr_of_eventuallyEq ((eventually_lt_nhds hlt).mono (fun z hz => f0 z hz.le))
  · intro x
    have hc0 : 0 ≤ c x := Real.smoothTransition.nonneg _
    have hc1 : c x ≤ 1 := Real.smoothTransition.le_one _
    have hD : 0 ≤ w x-A x := sub_nonneg.mpr (hA x)
    change A x ≤ A x+c x*(w x-A x) ∧ A x+c x*(w x-A x) ≤ w x
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hc0 hD)
    · linarith [mul_le_mul_of_nonneg_right hc1 hD]
