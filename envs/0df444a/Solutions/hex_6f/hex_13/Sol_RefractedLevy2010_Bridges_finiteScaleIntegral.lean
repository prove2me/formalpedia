-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteScaleIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:41:46.254473+00:00
-- url     : https://prove2.me/submissions/748a8612-0b69-4d8d-8426-7fd883d8ba9b

import Mathlib

open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem solution {ι : Type*} [Fintype ι] (E ρ : ι → ℝ)
    (V : ℝ → ℝ) (hV : ∀ t ≥ (0:ℝ),V t=∑ j,E j*Real.exp (ρ j*t))
    (hρ : ∀ j,ρ j≠0) (x : ℝ) (hx : 0≤x) :
    (∫ t in (0:ℝ)..x,V t)=∑ j,E j/ρ j*(Real.exp (ρ j*x)-1) := by
  let G (j : ι) (t : ℝ) := E j*Real.exp (ρ j*t)
  have hGc (j : ι) : Continuous (G j) := by dsimp only [G]; fun_prop
  have hE : (∫ t in (0:ℝ)..x,V t)=∫ t in (0:ℝ)..x,∑ j,G j t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) x := uIcc_of_le hx ▸ ht
    exact hV t ht'.1
  rw [hE,intervalIntegral.integral_finsetSum (fun j _ => (hGc j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  let F (t : ℝ) := E j/ρ j*Real.exp (ρ j*t)
  have hD (t : ℝ) : HasDerivAt F (G j t) t := by
    have H := (((hasDerivAt_id t).const_mul (ρ j)).exp).const_mul (E j/ρ j)
    have he : E j/ρ j*(Real.exp (ρ j*t)*(ρ j*1)) = E j*Real.exp (ρ j*t) := by
      field_simp [hρ j]
    simpa only [F,G,id_eq,he] using H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) ((hGc j).intervalIntegrable _ _)]
  dsimp only [F]
  rw [mul_zero,Real.exp_zero]
  ring
