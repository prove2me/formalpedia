-- Prove2me | solution 1 for Auto.mem_convexHull_perm_of_forall_dot_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:19:05.407474+00:00
-- url     : https://prove2.me/submissions/46693c16-5bae-4ca9-8b77-b7807c6c179e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n : ℕ} (b x : Fin n → ℝ)
    (h : ∀ c : Fin n → ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∑ i, c i * x i ≤ ∑ i, c i * b (σ i)) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) := by
  classical
  set t := convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) with ht
  by_contra hx
  have hfin : (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)).Finite := Set.finite_range _
  obtain ⟨f, u, hfx, hfb⟩ := _root_.geometric_hahn_banach_point_closed (E := Fin n → ℝ) (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) hx
  have hrep : ∀ y : Fin n → ℝ, f y = ∑ i, f (Pi.single i 1) * y i := by
    intro y
    conv_lhs => rw [show y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp [map_smul, mul_comm]
  obtain ⟨σ, hσ⟩ := h (fun i => - f (Pi.single i 1))
  have hmem : (fun i ↦ b (σ i)) ∈ t := subset_convexHull ℝ _ ⟨σ, rfl⟩
  have h1 := hfb _ hmem
  rw [hrep] at h1 hfx
  have e : ∀ z : Fin n → ℝ, ∑ i, -f (Pi.single i 1) * z i = -∑ i, f (Pi.single i 1) * z i := by
    intro z; rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring
  rw [e, e] at hσ
  linarith
