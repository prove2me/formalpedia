-- Prove2me | solution 1 for LeeYangGap.SpectralGap.asano_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:43.548195+00:00
-- url     : https://prove2.me/submissions/c83e6e74-a805-465c-a57e-307e06e72b23

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_f0.hex_9c.Thm_LeeYangGap_SpectralGap_asano_diagonal
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem solution {n : ℕ} (K₁ K₂ : QOp n) (h₁ : IsLY K₁) (h₂ : IsLY K₂)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) : IsLY (K₁ * diagWeight y * K₂) := by
  intro z w hz hw
  let L : Config n → ℂ := fun a => ∑ x : Config n, (∏ i, z i ^ (x i).val) * K₁ x a
  let Rr : Config n → ℂ := fun b => ∑ x' : Config n, K₂ b x' * ∏ i, w i ^ (x' i).val
  have hM : ∀ x x', (K₁ * diagWeight y * K₂) x x' =
      ∑ a, K₁ x a * (∏ i, y i ^ (a i).val) * K₂ a x' := by
    intro x x'
    rw [Matrix.mul_apply]
    simp only [diagWeight, Matrix.mul_diagonal]
  have key := asano_diagonal (fun a b => L a * Rr b) ?_ y hy
  · convert key using 1
    simp only [genPoly, hM, L, Rr, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun x' _ => ?_
    ring
  · intro u v hu hv
    have e : ∑ a : Config n, ∑ b : Config n, L a * Rr b * (∏ i, u i ^ (a i).val) *
        ∏ i, v i ^ (b i).val = genPoly K₁ z u * genPoly K₂ v w := by
      have g1 : genPoly K₁ z u = ∑ a, L a * ∏ i, u i ^ (a i).val := by
        unfold genPoly
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [L, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      have g2 : genPoly K₂ v w = ∑ b, (∏ i, v i ^ (b i).val) * Rr b := by
        unfold genPoly
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Rr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        ring
      rw [g1, g2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e]
    exact mul_ne_zero (h₁ z u hz hu) (h₂ v w hv hw)
