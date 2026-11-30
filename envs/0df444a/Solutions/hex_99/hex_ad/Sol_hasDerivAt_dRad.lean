-- Prove2me | solution 1 for hasDerivAt_dRad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:44.806773+00:00
-- url     : https://prove2.me/submissions/8d3feafb-0f34-4b0e-adde-ee9150355c79

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (θ : ℝ) : HasDerivAt (fun t => dRad G r t) (dMix G r θ) θ := by
  have hmem := circ_mem_ball hr θ
  have hd : DifferentiableAt ℂ (deriv G) (r * exp (θ * I)) :=
    ((hG.deriv isOpen_ball) _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  have he : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (θ * I) * I) θ := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
    exact h2.cexp
  have h1 : HasDerivAt (fun t : ℝ => (r : ℂ) * exp (t * I)) (r * (exp (θ * I) * I)) θ :=
    he.const_mul _
  have h2 := hd.hasDerivAt.comp θ h1
  have h := he.mul h2
  unfold dRad dMix
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h
  · funext s
    rfl
  · simp only [Function.comp_apply]
    ring
