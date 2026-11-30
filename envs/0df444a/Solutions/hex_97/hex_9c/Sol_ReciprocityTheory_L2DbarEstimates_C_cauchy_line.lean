-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.C.cauchy_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:56:24.722574+00:00
-- url     : https://prove2.me/submissions/e7fd73f5-b4f5-4d89-9280-ad4c0a4f9e21

import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
import Definitions.hex_b0.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutA
import Theorems.hex_01.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_C_deriv_slice
import Theorems.hex_6d.hex_4f.Thm_ReciprocityTheory_L2DbarEstimates_C_cauchy_deriv_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.L2DbarEstimates.C
theorem _root_.solution {Ω : Set (V n)} {F : V n → ℂ} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    {z e : V n} (he : ‖e‖ = 1) {r M : ℝ} (hr : 0 < r) (hsub : closedBall z r ⊆ Ω)
    (hM : ∀ w ∈ closedBall z r, ‖F w‖ ≤ M) :
    ‖fderiv ℂ F z e‖ ≤ M / r ∧ ‖complexLineSecondDeriv F z e‖ ≤ 4 * M / r ^ 2 := by
  have hU : IsOpen {l : ℂ | z + l • e ∈ Ω} := hΩ.preimage (by fun_prop)
  have hg : DifferentiableOn ℂ (fun l : ℂ => F (z + l • e)) {l : ℂ | z + l • e ∈ Ω} :=
    hF.comp (by fun_prop) (fun l hl => hl)
  have hball : ∀ l ∈ closedBall (0 : ℂ) r, z + l • e ∈ closedBall z r := by
    intro l hl
    rw [mem_closedBall, dist_eq_norm] at hl ⊢
    simpa [norm_smul, he] using hl
  have hsubU : closedBall (0 : ℂ) r ⊆ {l : ℂ | z + l • e ∈ Ω} := fun l hl => hsub (hball l hl)
  have hM' : ∀ l ∈ closedBall (0 : ℂ) r, ‖F (z + l • e)‖ ≤ M := fun l hl => hM _ (hball l hl)
  have hd0 : deriv (fun l : ℂ => F (z + l • e)) 0 = fderiv ℂ F z e := by
    have h1 := deriv_slice hΩ hF (z := z) (e := e) (l := 0)
      (by simpa using hsub (mem_closedBall_self hr.le))
    simpa using h1
  refine ⟨?_, ?_⟩
  · rw [← hd0]
    exact cauchy_deriv_le hr (hg.mono hsubU) hM'
  · have hr2 : 0 < r / 2 := by positivity

    have hb2 : ∀ w ∈ closedBall (0 : ℂ) (r / 2),
        ‖deriv (fun l : ℂ => F (z + l • e)) w‖ ≤ M / (r / 2) := by
      intro w hw
      have hsub2 : closedBall w (r / 2) ⊆ closedBall (0 : ℂ) r := by
        intro l hl
        rw [mem_closedBall] at hl hw ⊢
        calc dist l 0 ≤ dist l w + dist w 0 := dist_triangle _ _ _
          _ ≤ r / 2 + r / 2 := add_le_add hl hw
          _ = r := by ring
      exact cauchy_deriv_le hr2 ((hg.mono hsubU).mono hsub2) (fun l hl => hM' l (hsub2 hl))
    have hdd := cauchy_deriv_le hr2 ((hg.deriv hU).mono
      (fun l hl => hsubU (closedBall_subset_closedBall (by linarith) hl))) hb2
    show ‖deriv (deriv fun l : ℂ => F (z + l • e)) 0‖ ≤ 4 * M / r ^ 2
    calc ‖deriv (deriv fun l : ℂ => F (z + l • e)) 0‖ ≤ M / (r / 2) / (r / 2) := hdd
      _ = 4 * M / r ^ 2 := by field_simp; ring
end ReciprocityTheory.L2DbarEstimates.C
