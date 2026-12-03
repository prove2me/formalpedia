-- Prove2me | solution 1 for FairKMeans.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:44.708707+00:00
-- url     : https://prove2.me/submissions/1b688545-6eaf-434d-ba1f-ddd1bf934adc

import Definitions.hex_00.hex_29.Def_FairKMeans_Model
import Definitions.hex_a2.hex_65.Def_FairKMeans_RelaxedSolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace
open FairKMeans

namespace P2M_FairKMeansMix

variable {d n m s s₁ s₂ : ℕ}

theorem cen_scale (I : Instance d n m) (φ : Fin n → Fin s → ℝ) (a : ℝ) (ha : a ≠ 0)
    (j : Fin s) :
    cen I (fun p j => a * φ p j) j = cen I φ j := by
  simp only [cen, clusterWeight, mul_smul]
  rw [← Finset.mul_sum, ← Finset.smul_sum, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]

theorem weighted_cen_scale (I : Instance d n m) (φ : Fin n → Fin s → ℝ)
    (a : ℝ) (p : Fin n) (j : Fin s) :
    (a * φ p j) • cen I (fun p j => a * φ p j) j =
      a • (φ p j • cen I φ j) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [cen_scale I φ a ha, mul_smul]

theorem weighted_cost_scale (I : Instance d n m) (φ : Fin n → Fin s → ℝ)
    (a : ℝ) (p : Fin n) (j : Fin s) :
    (a * φ p j) * ‖I.pts p - cen I (fun p j => a * φ p j) j‖ ^ 2 =
      a * (φ p j * ‖I.pts p - cen I φ j‖ ^ 2) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [cen_scale I φ a ha]
    ring

theorem cen_mix_left (I : Instance d n m) (θ : ℝ)
    (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ) (j : Fin s₁) :
    cen I (mixAssign θ φ₁ φ₂) (Fin.castAdd s₂ j) =
      cen I (fun p j => (1 - θ) * φ₁ p j) j := by
  simp only [cen, clusterWeight, mixAssign, Fin.append_left, Pi.smul_apply, smul_eq_mul]

theorem cen_mix_right (I : Instance d n m) (θ : ℝ)
    (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ) (j : Fin s₂) :
    cen I (mixAssign θ φ₁ φ₂) (Fin.natAdd s₁ j) =
      cen I (fun p j => θ * φ₂ p j) j := by
  simp only [cen, clusterWeight, mixAssign, Fin.append_right, Pi.smul_apply, smul_eq_mul]

theorem CT_mix (I : Instance d n m) (θ : ℝ)
    (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ) :
    CT I (mixAssign θ φ₁ φ₂) = (1 - θ) * CT I φ₁ + θ * CT I φ₂ := by
  unfold CT
  simp_rw [Fin.sum_univ_add, cen_mix_left, cen_mix_right]
  simp only [mixAssign, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
  simp_rw [weighted_cost_scale]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem nu_mix (I : Instance d n m) (θ : ℝ)
    (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ) (p : Fin n) :
    nu I (mixAssign θ φ₁ φ₂) p = (1 - θ) • nu I φ₁ p + θ • nu I φ₂ p := by
  unfold nu
  rw [Fin.sum_univ_add]
  simp_rw [cen_mix_left, cen_mix_right]
  simp only [mixAssign, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
  simp_rw [weighted_cen_scale]
  simp only [← Finset.smul_sum]

theorem quadratic_mix (x u v : E d) (θ : ℝ) :
    ‖x - ((1 - θ) • u + θ • v)‖ ^ 2 =
      ‖x - u‖ ^ 2 - θ * (2 * ⟪u - x, u - x⟫_ℝ - 2 * ⟪u - x, v - x⟫_ℝ) +
        θ ^ 2 * ‖u - v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  ring

theorem Cnu_mix (I : Instance d n m) (θ : ℝ)
    (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ) :
    Cnu I (mixAssign θ φ₁ φ₂) = Cnu I φ₁ -
        2 * θ * ∑ p, ⟪nu I φ₁ p - I.pts p, nu I φ₁ p - I.pts p⟫_ℝ +
        2 * θ * ∑ p, ⟪nu I φ₁ p - I.pts p, nu I φ₂ p - I.pts p⟫_ℝ +
        θ ^ 2 * ∑ p, ‖nu I φ₁ p - nu I φ₂ p‖ ^ 2 := by
  unfold Cnu
  simp_rw [nu_mix, quadratic_mix]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] <;> ring

end P2M_FairKMeansMix

theorem solution {d n m s₁ s₂ : ℕ} (I : Instance d n m) (ρ : ℝ) (hρ : 1 ≤ ρ) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (φ₁ : Fin n → Fin s₁ → ℝ) (φ₂ : Fin n → Fin s₂ → ℝ)
    (h₁ : IsRelaxed I φ₁) (h₂ : IsRelaxed I φ₂) :
    CT I (mixAssign θ φ₁ φ₂) = (1 - θ) * CT I φ₁ + θ * CT I φ₂ ∧
      (∀ p, nu I (mixAssign θ φ₁ φ₂) p = (1 - θ) • nu I φ₁ p + θ • nu I φ₂ p) ∧
      Psi I ρ (mixAssign θ φ₁ φ₂) =
        Psi I ρ φ₁ - θ * (linCost I ρ φ₁ φ₁ - linCost I ρ φ₁ φ₂)
          + lam ρ * θ ^ 2 * ∑ p, ‖nu I φ₁ p - nu I φ₂ p‖ ^ 2 := by
  refine ⟨P2M_FairKMeansMix.CT_mix I θ φ₁ φ₂,
    P2M_FairKMeansMix.nu_mix I θ φ₁ φ₂, ?_⟩
  unfold Psi linCost
  rw [P2M_FairKMeansMix.CT_mix, P2M_FairKMeansMix.Cnu_mix]
  ring
