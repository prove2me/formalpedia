-- Prove2me | solution 1 for UncoupledDyn.Continuum.jacobian_block_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:53:48.944953+00:00
-- url     : https://prove2.me/submissions/db764f63-6b10-4575-a7b6-5d334d41a15f

import Mathlib
import Definitions.hex_d6.hex_71.Def_UncoupledDyn_Continuum_Setting

open UncoupledDyn.Continuum

lemma ujb_key (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hd : DifferentiableAt ℝ f 0) (i : Fin 2)
    (hvan : ∀ᶠ w in nhds (0 : ℂ), f (fun m => if m = i then 2 * w else w) i = 0) (w : ℂ) :
    (fderiv ℝ f 0 (Pi.single (i + 1) w)) i = -2 * (fderiv ℝ f 0 (Pi.single i w)) i := by
  let P : ℂ →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi (fun m => if m = i then (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ
      else ContinuousLinearMap.id ℝ ℂ)
  have hP : ∀ w, P w = fun m => if m = i then 2 * w else w := by
    intro w; ext m; by_cases h : m = i <;> simp [P, h]
  have hP0 : P 0 = 0 := map_zero P
  have h1 : HasFDerivAt (fun w => f (P w) i)
      ((ContinuousLinearMap.proj i).comp ((fderiv ℝ f 0).comp P)) 0 := by
    have hd' : HasFDerivAt f (fderiv ℝ f 0) (P 0) := by rw [hP0]; exact hd.hasFDerivAt
    have := hd'.comp (0 : ℂ) P.hasFDerivAt
    exact (hasFDerivAt_apply i _).comp _ this
  have h2 : HasFDerivAt (fun w => f (P w) i) (0 : ℂ →L[ℝ] ℂ) 0 := by
    refine (hasFDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hvan] with w hw
    rw [hP]; exact hw
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h3
  rw [show (0 : ℂ →L[ℝ] ℂ) w = 0 from rfl] at h3
  have hsplit : P w = Pi.single i ((2 : ℝ) • w) + Pi.single (i + 1) w := by
    rw [hP]; ext m
    fin_cases i <;> fin_cases m <;> simp
  rw [hsplit, map_add, Pi.single_smul', map_smul] at h3
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at h3
  push_cast at h3
  linear_combination h3

theorem solution (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (hf : ContDiffOn ℝ 1 f X)
    (hvan : ∀ i : Fin 2, ∀ᶠ w in nhds (0 : ℂ), f (fun m => if m = i then 2 * w else w) i = 0) :
    jacOf f 0 = blockJ (ownJacOf f 0 0) (ownJacOf f 1 0) := by
  have hX : X ∈ nhds (0 : Fin 2 → ℂ) :=
    set_pi_mem_nhds Set.finite_univ (fun _ _ => Metric.closedBall_mem_nhds _ one_pos)
  have hd : DifferentiableAt ℝ f 0 := (hf.contDiffAt hX).differentiableAt one_ne_zero
  have hfd : fderivWithin ℝ f X 0 = fderiv ℝ f 0 := fderivWithin_of_mem_nhds hX
  ext ⟨a, k⟩ ⟨b, l⟩
  have k0 := ujb_key f hd 0 (hvan 0) (basisVec l)
  have k1 := ujb_key f hd 1 (hvan 1) (basisVec l)
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp_all [jacOf, blockJ, ownJacOf, coord]
