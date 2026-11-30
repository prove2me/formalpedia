-- Prove2me | solution 1 for IDPDilation.idp_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:37.995684+00:00
-- url     : https://prove2.me/submissions/dafaf00b-afe5-46f4-a9fd-769b7401d294

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise
open FourBlockIP.FPT

theorem solution {n₁ n₂ : ℕ} (Q₁ : Set (Fin n₁ → ℝ)) (Q₂ : Set (Fin n₂ → ℝ))
    (h₁ : HasIDP Q₁) (h₂ : HasIDP Q₂) :
    HasIDP {x : Fin (n₁ + n₂) → ℝ |
      (fun i => x (Fin.castAdd n₂ i)) ∈ Q₁ ∧ (fun i => x (Fin.natAdd n₁ i)) ∈ Q₂} := by
  classical
  intro k x hx
  obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := Set.mem_smul_set.mp hx
  set x₁ : Fin n₁ → ℤ := fun i => x (Fin.castAdd n₂ i) with hx₁
  set x₂ : Fin n₂ → ℤ := fun i => x (Fin.natAdd n₁ i) with hx₂
  have hm1 : castVec x₁ ∈ (k : ℝ) • Q₁ := by
    refine Set.mem_smul_set.mpr ⟨_, hy1, ?_⟩
    funext i
    have := congrFun hxy (Fin.castAdd n₂ i)
    simpa [castVec, hx₁] using this
  have hm2 : castVec x₂ ∈ (k : ℝ) • Q₂ := by
    refine Set.mem_smul_set.mpr ⟨_, hy2, ?_⟩
    funext i
    have := congrFun hxy (Fin.natAdd n₁ i)
    simpa [castVec, hx₂] using this
  obtain ⟨xs₁, hq₁, hs₁⟩ := h₁ k x₁ hm1
  obtain ⟨xs₂, hq₂, hs₂⟩ := h₂ k x₂ hm2
  refine ⟨fun j => Fin.append (xs₁ j) (xs₂ j), fun j => ⟨?_, ?_⟩, ?_⟩
  · have : (fun i => castVec (Fin.append (xs₁ j) (xs₂ j)) (Fin.castAdd n₂ i)) = castVec (xs₁ j) := by
      funext i; simp [castVec]
    simpa only [this] using hq₁ j
  · have : (fun i => castVec (Fin.append (xs₁ j) (xs₂ j)) (Fin.natAdd n₁ i)) = castVec (xs₂ j) := by
      funext i; simp [castVec]
    simpa only [this] using hq₂ j
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := congrFun hs₁ i
      simp only [hx₁] at this
      rw [this, Finset.sum_apply, Finset.sum_apply]
      simp
    · have := congrFun hs₂ i
      simp only [hx₂] at this
      rw [this, Finset.sum_apply, Finset.sum_apply]
      simp
