-- Prove2me | solution 1 for TaylorBound.taylor_order_one_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:35.766059+00:00
-- url     : https://prove2.me/submissions/4b6af194-8c57-4d68-a56c-10483428569d

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2
import Theorems.hex_27.hex_fd.Thm_TaylorBound_deriv_differentiable_of_contDiff2
import Theorems.hex_82.hex_8d.Thm_TaylorBound_taylor_order_one

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (hba : b < a) :
    ∃ ξ ∈ Ioo b a,
    f b = f a + deriv f a * (b - a) + (1/2) * deriv (deriv f) ξ * (b - a)^2 := by
  -- Define g(t) = f(a - t) and apply taylor_order_one to g
  let g : ℝ → ℝ := fun t => f (a - t)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.sub contDiff_id)
  have hab : (0 : ℝ) < a - b := sub_pos.mpr hba
  obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := taylor_order_one hg hab
  use a - ξ'
  constructor
  · -- Show a - ξ' ∈ Ioo b a
    simp only [Set.mem_Ioo] at hξ'_mem ⊢
    constructor <;> linarith [hξ'_mem.1, hξ'_mem.2]
  · -- Show the Taylor formula
    have hg0 : g 0 = f a := by simp [g]
    have hgab : g (a - b) = f b := by simp [g]
    -- Compute g'(0) = -f'(a)
    have hg' : ∀ t, deriv g t = -deriv f (a - t) := by
      intro t
      have hd : DifferentiableAt ℝ f (a - t) := (differentiable_of_contDiff2 hf).differentiableAt
      have hinner : DifferentiableAt ℝ (fun s => a - s) t :=
        (differentiableAt_const a).sub differentiableAt_id
      have hcomp := deriv_comp t hd hinner
      -- deriv (fun s => a - s) t = -(deriv id t) = -1
      have hinner_deriv : deriv (fun s => a - s) t = -1 := by
        have h1 := deriv_const_sub (f := id) a (x := t)
        simp only [id_eq, deriv_id] at h1
        exact h1
      simp only [Function.comp_def] at hcomp
      rw [hcomp, hinner_deriv]; ring
    have hg'0 : deriv g 0 = -deriv f a := by rw [hg']; simp
    -- Compute g''(ξ') = f''(a - ξ')
    have hg'' : ∀ t, deriv (deriv g) t = deriv (deriv f) (a - t) := by
      intro t
      have heq : deriv g = fun s => -deriv f (a - s) := funext hg'
      rw [heq]
      have hd : DifferentiableAt ℝ (deriv f) (a - t) :=
        (deriv_differentiable_of_contDiff2 hf).differentiableAt
      have hinner : DifferentiableAt ℝ (fun s => a - s) t :=
        (differentiableAt_const a).sub differentiableAt_id
      -- deriv (fun s => -deriv f (a - s)) t = -(deriv (fun s => deriv f (a - s)) t)
      have hcomp := deriv_comp t hd hinner
      have hinner_deriv : deriv (fun s => a - s) t = -1 := by
        have h1 := deriv_const_sub (f := id) a (x := t)
        simp only [id_eq, deriv_id] at h1
        exact h1
      simp only [Function.comp_def] at hcomp
      have hneg : deriv (fun s => -deriv f (a - s)) t = -deriv (fun s => deriv f (a - s)) t := by
        exact deriv.neg
      rw [hneg, hcomp, hinner_deriv]
      ring
    have hg''ξ : deriv (deriv g) ξ' = deriv (deriv f) (a - ξ') := hg'' ξ'
    -- Now substitute into hξ'_eq
    have hsq : (a - b)^2 = (b - a)^2 := by ring
    calc f b = g (a - b) := hgab.symm
      _ = g 0 + deriv g 0 * ((a - b) - 0) + (1/2) * deriv (deriv g) ξ' * ((a - b) - 0)^2 := hξ'_eq
      _ = f a + (-deriv f a) * (a - b) + (1/2) * deriv (deriv f) (a - ξ') * (a - b)^2 := by
          rw [hg0, hg'0, hg''ξ]; ring_nf
      _ = f a + deriv f a * (b - a) + (1/2) * deriv (deriv f) (a - ξ') * (b - a)^2 := by
          rw [hsq]; ring
end TaylorBound
