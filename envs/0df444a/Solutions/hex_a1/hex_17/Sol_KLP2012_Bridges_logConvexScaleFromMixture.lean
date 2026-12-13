-- Prove2me | solution 1 for KLP2012.Bridges.logConvexScaleFromMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:34.423248+00:00
-- url     : https://prove2.me/submissions/a1b1fa06-9f65-48cb-80ca-be87e445c1b4

import Mathlib
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_e1.hex_70.Thm_KLP2012_Bridges_tiltedMomentStrictVariance

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : 0<μ (Ioi 0))
    (A p : ℝ) (hA : 0<A) (hp : 0<p) (W : ℝ → ℝ)
    (hW : ∀ x>0,W x=A*Real.exp (p*x) - ∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ) :
    (∀ x>0,0<deriv W x) ∧ StrictConvexOn ℝ (Ioi 0) (fun x=>Real.log (deriv W x)) := by
  let D := deriv W
  let D₁ := deriv D
  let D₂ := deriv D₁
  let P (x : ℝ) := A*p*Real.exp (p*x)
  let M (n : ℕ) (x : ℝ) := ∫ t in Ioi (0:ℝ), t^n*Real.exp (-x*t) ∂μ
  obtain ⟨he,hd⟩ := Noba2018.Periodic.laplaceMixtureCurve μ A p W hW
  have e0 (x : ℝ) (hx : 0<x) : D x=P x+M 1 x := by
    simpa [D,M,P,iteratedDeriv_one,sub_eq_add_neg] using he 1 x hx
  have e1 (x : ℝ) (hx : 0<x) : D₁ x=p*P x-M 2 x := by
    have H := he 2 x hx
    rw [show A*p^2*Real.exp (p*x)=p*P x by dsimp [P];ring] at H
    simpa [D₁,D,M,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using H
  have e2 (x : ℝ) (hx : 0<x) : D₂ x=p^2*P x+M 3 x := by
    have H := he 3 x hx
    rw [show A*p^3*Real.exp (p*x)=p^2*P x by dsimp [P];ring] at H
    norm_num [D₂,D₁,D,M,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one,sub_eq_add_neg] at H ⊢
    exact H
  have hD (x : ℝ) (hx : 0<x) : HasDerivAt D (D₁ x) x := by
    simpa only [D,D₁,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using hd 1 x hx
  have hD₁ (x : ℝ) (hx : 0<x) : HasDerivAt D₁ (D₂ x) x := by
    simpa only [D,D₁,D₂,iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using hd 2 x hx
  have hP (x : ℝ) : 0<P x := mul_pos (mul_pos hA hp) (Real.exp_pos _)
  have hPos (x : ℝ) (hx : 0<x) : 0<D x := by
    have H := KLP2012.Bridges.tiltedMomentStrictVariance μ hμ p x hp hx
    rw [e0 x hx]
    exact add_pos (hP x) H.1
  have hNum (x : ℝ) (hx : 0<x) : 0<D₂ x*D x-(D₁ x)^2 := by
    obtain ⟨hM,hCS,hStrict⟩ := KLP2012.Bridges.tiltedMomentStrictVariance μ hμ p x hp hx
    change 0<M 1 x at hM
    change (M 2 x)^2≤M 1 x*M 3 x at hCS
    change 0<p^2*M 1 x+2*p*M 2 x+M 3 x at hStrict
    rw [e0 x hx,e1 x hx,e2 x hx]
    nlinarith only [hCS,mul_pos (hP x) hStrict]
  let F (x : ℝ) := Real.log (D x)
  have hF (x : ℝ) (hx : 0<x) : HasDerivAt F (D₁ x/D x) x := (hD x hx).log (hPos x hx).ne'
  refine ⟨hPos, strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_⟩
  · intro x hx
    exact (hF x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hQ := (hD₁ x hx).div (hD x hx) (hPos x hx).ne'
    have heq : (fun y=>D₁ y/D y) =ᶠ[𝓝 x] deriv F := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hF y hy).deriv.symm
    change 0<deriv (deriv F) x
    rw [(hQ.congr_of_eventuallyEq heq.symm).deriv]
    simpa only [pow_two] using div_pos (hNum x hx) (sq_pos_of_pos (hPos x hx))
