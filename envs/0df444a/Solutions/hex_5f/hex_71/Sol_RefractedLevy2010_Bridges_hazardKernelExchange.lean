-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hazardKernelExchange
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:25.075947+00:00
-- url     : https://prove2.me/submissions/cf549367-221c-488c-8a1d-9430e8a83163

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (F : ℝ → ℝ → ℝ) (k A : ℝ → ℝ)
    (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : Integrable (fun p : ℝ × ℝ => k p.1*F p.1 p.2*A p.2) (μ.prod ν)) :
    Integrable (fun x => k x*(∫ y,F x y*A y ∂ν)) μ ∧
      Integrable (fun y => A y*(∫ x,k x*F x y ∂μ)) ν ∧
      (∫ y,A y*(∫ x,k x*F x y ∂μ) ∂ν) =
        ∫ x,k x*(∫ y,F x y*A y ∂ν) ∂μ := by
  let G (x y : ℝ) := k x*F x y*A y
  have hG : Integrable (Function.uncurry G) (μ.prod ν) := h
  have hr (x : ℝ) : (∫ y,G x y ∂ν)=k x*(∫ y,F x y*A y ∂ν) := by
    simp_rw [G,mul_assoc,integral_const_mul]
  have hc (y : ℝ) : (∫ x,G x y ∂μ)=A y*(∫ x,k x*F x y ∂μ) := by
    rw [show (fun x => G x y) = fun x => A y*(k x*F x y) by funext x; dsimp [G]; ring,
      integral_const_mul]
  have hI := hG.integral_prod_left
  have hJ := hG.integral_prod_right
  change Integrable (fun x => ∫ y,G x y ∂ν) μ at hI
  change Integrable (fun y => ∫ x,G x y ∂μ) ν at hJ
  simp_rw [hr] at hI
  simp_rw [hc] at hJ
  refine ⟨hI,hJ,?_⟩
  have hEq := integral_integral_swap hG
  rw [show (fun y => ∫ x,G x y ∂μ)=fun y=>A y*(∫ x,k x*F x y ∂μ) from funext hc,
    show (fun x=>∫ y,G x y ∂ν)=fun x=>k x*(∫ y,F x y*A y ∂ν) from funext hr] at hEq
  exact hEq.symm
