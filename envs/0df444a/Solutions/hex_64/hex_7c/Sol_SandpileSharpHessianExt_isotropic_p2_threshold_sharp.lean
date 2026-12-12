-- Prove2me | solution 1 for SandpileSharpHessianExt.isotropic_p2_threshold_sharp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:18:18.760672+00:00
-- url     : https://prove2.me/submissions/99277ca2-f17a-4075-a5ac-ae264d74307d

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_e0.hex_8a.Thm_SandpileSharpHessianExt_int_sq_nonneg

open SandpileSharpHessianExt

theorem solution :
    (∀ (S lam α β γ : Int), 1 ≤ S → 2 * lam < S →
      (∀ v1 v2 : Int, -lam * (v1 * v1 + v2 * v2) ≤ α * v1 * v1 + 2 * β * v1 * v2 + γ * v2 * v2) →
      0 < α + γ - 2 * β →
      (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β)) ∧
    (∀ (k : Int), 1 ≤ k →
      let S := 2 * k
      let lam := k
      let α := -k
      let β : Int := 0
      let γ := 2 * k
      (2 * lam = S) ∧
      (∀ v1 v2 : Int, -lam * (v1 * v1 + v2 * v2) ≤ α * v1 * v1 + 2 * β * v1 * v2 + γ * v2 * v2) ∧
      (0 < α + γ - 2 * β) ∧
      ¬(-S < 2 * α)) := by
  constructor
  · intro S lam α β γ hS hlam hiso hdiff
    have h10 := hiso 1 0
    have h01 := hiso 0 1
    have h11 := hiso 1 1
    refine ⟨by omega, by omega, by omega, hdiff⟩
  · intro k hk
    refine ⟨by omega, ?_, by omega, by omega⟩
    intro v1 v2
    have hsq : 0 ≤ v2 * v2 := int_sq_nonneg v2
    have h3k : 0 ≤ 3 * k * (v2 * v2) := Int.mul_nonneg (by omega) hsq
    have h1 : -k * (v1 * v1 + v2 * v2) = (-k) * (v1 * v1) + (-k) * (v2 * v2) := Int.mul_add (-k) _ _
    have h2 : (-k) * (v1 * v1) = -k * v1 * v1 := (Int.mul_assoc (-k) v1 v1).symm
    have h3 : (2 * k) * (v2 * v2) = 2 * k * v2 * v2 := (Int.mul_assoc (2 * k) v2 v2).symm
    have h4 : (2 * k) * (v2 * v2) - (-k) * (v2 * v2) = 3 * k * (v2 * v2) := by
      have ha : (2 * k) * (v2 * v2) + k * (v2 * v2) = (2 * k + k) * (v2 * v2) :=
        (Int.add_mul (2 * k) k (v2 * v2)).symm
      have hb : (-k) * (v2 * v2) = -(k * (v2 * v2)) := Int.neg_mul k (v2 * v2)
      have hc : 2 * k + k = 3 * k := by omega
      rw [hc] at ha
      omega
    omega
