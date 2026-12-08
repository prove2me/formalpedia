-- Prove2me | solution 1 for Noba2018.Periodic.gaussianRootRescaling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:03:53.260772+00:00
-- url     : https://prove2.me/submissions/7a81b05a-1480-4263-bcc7-d7bb22765b98

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Transfer a quadratic exponent limit and its one-order-smaller correction
to the rate-parametrized positive root. The correction scale keeps the sign
of the original Lévy drift, including divergence to infinity. -/
theorem solution (ψ θ : ℝ → ℝ) (σ q : ℝ) (hσ : 0 < σ)
    (hθ : Tendsto θ atTop atTop)
    (hRoot : ∀ᶠ r in atTop, ψ (θ r) = q+r)
    (hQ : Tendsto (fun s : ℝ => ψ s/s^2) atTop (𝓝 (σ^2/2))) :
    let D (s : ℝ) := (ψ s-(σ^2/2)*s^2)/s
    let B (r : ℝ) := σ*θ r/Real.sqrt (2*r)
    let R (r : ℝ) := σ/Real.sqrt (2*r)*(r-(σ^2/2)*(θ r)^2)
    Tendsto B atTop (𝓝 1) ∧
    (∀ a, Tendsto D atTop (𝓝 a) → Tendsto R atTop (𝓝 a)) ∧
    (Tendsto D atTop atTop → Tendsto R atTop atTop) := by
  dsimp only
  let D (s : ℝ) := (ψ s-(σ^2/2)*s^2)/s
  let B (r : ℝ) := σ*θ r/Real.sqrt (2*r)
  let R (r : ℝ) := σ/Real.sqrt (2*r)*(r-(σ^2/2)*(θ r)^2)
  have hθF : ∀ᶠ r in atTop, 0 < θ r := (tendsto_atTop.1 hθ 1).mono (fun r hr => zero_lt_one.trans_le hr)
  have hrF : ∀ᶠ r in atTop, 0 < (r : ℝ) := eventually_gt_atTop 0
  have hInv : Tendsto (fun r => (θ r)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hθ
  have hInv2 : Tendsto (fun r => q/(θ r)^2) atTop (𝓝 0) := by
    have H := (hInv.pow 2).const_mul q
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide),mul_zero,div_eq_mul_inv,inv_pow] using H
  have hN : Tendsto (fun r : ℝ => r/(θ r)^2) atTop (𝓝 (σ^2/2)) := by
    have H := (hQ.comp hθ).sub hInv2
    have H' : Tendsto (fun r : ℝ => ψ (θ r)/(θ r)^2-q/(θ r)^2) atTop (𝓝 (σ^2/2)) := by
      simpa only [Function.comp_apply,sub_zero] using H
    apply H'.congr'
    filter_upwards [hRoot] with r hr
    rw [hr,← sub_div]
    ring
  have hS : Tendsto (fun r : ℝ => Real.sqrt (2*(r/(θ r)^2))) atTop (𝓝 σ) := by
    have HH := Real.continuous_sqrt.continuousAt.tendsto.comp (hN.const_mul 2)
    have hσ2 : 2*(σ^2/2) = σ^2 := by ring
    simpa only [Function.comp_def,hσ2,Real.sqrt_sq_eq_abs,abs_of_pos hσ] using HH
  have hB : Tendsto B atTop (𝓝 1) := by
    have hσc : Tendsto (fun _ : ℝ => σ) atTop (𝓝 σ) := tendsto_const_nhds
    have H := hσc.div hS hσ.ne'
    have h' : Tendsto (fun r : ℝ => σ/Real.sqrt (2*(r/(θ r)^2))) atTop (𝓝 1) := by
      simpa only [div_self hσ.ne',Pi.div_def] using H
    apply h'.congr'
    filter_upwards [hθF,hrF] with r ht hr
    have hS₀ : Real.sqrt (2*(r/(θ r)^2)) = Real.sqrt (2*r)/θ r := by
      rw [show 2*(r/(θ r)^2) = (2*r)/(θ r)^2 by ring,Real.sqrt_div (by positivity),
        Real.sqrt_sq_eq_abs,abs_of_pos ht]
    unfold B
    rw [hS₀,div_div_eq_mul_div]
  have hE : R =ᶠ[atTop] fun r => B r*(D (θ r)-q/θ r) := by
    filter_upwards [hRoot,hθF,hrF] with r hr ht hrpos
    have hSneq : Real.sqrt (2*r) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    dsimp [R,B,D]
    rw [hr]
    field_simp [ht.ne',hSneq] <;> ring
  have hq0 : Tendsto (fun r => q/θ r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul q
  refine ⟨hB,?_,?_⟩
  · intro a ha
    have HH := hB.mul ((ha.comp hθ).sub hq0)
    simpa only [Function.comp_apply,sub_zero,one_mul] using HH.congr' hE.symm
  · intro hi
    have H : Tendsto (fun r => D (θ r)-q/θ r) atTop atTop := by
      have hi' : Tendsto (fun r => D (θ r)) atTop atTop := hi.comp hθ
      simp only [sub_eq_add_neg]
      exact hi'.atTop_add hq0.neg
    have HH := Tendsto.pos_mul_atTop zero_lt_one hB H
    exact HH.congr' hE.symm

#print axioms solution
