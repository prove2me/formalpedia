-- Prove2me | solution 1 for MindUploadingTheory.joint_linear_target_recovery_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T18:49:59.827676+00:00
-- url     : https://prove2.me/submissions/5b09bf8f-cbb8-4ae5-a826-fa43b92e30ea

import Mathlib

theorem solution
    {n m r k : ℕ}
    (O : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin r) (Fin n) ℝ) :
    (∃ D : (Fin k → Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ),
      ∀ x : Fin n → ℝ, D (fun i => (O i).mulVec x) = K.mulVec x) ↔
    (∀ v : Fin n → ℝ,
      (∀ i : Fin k, (O i).mulVec v = 0) → K.mulVec v = 0) := by
  constructor
  · rintro ⟨D, hD⟩ v hv
    rw [← hD v]
    have : (fun i => (O i).mulVec v) = 0 := funext hv
    rw [this, map_zero]
  · intro h
    let T : (Fin n → ℝ) →ₗ[ℝ] (Fin k → Fin m → ℝ) :=
      { toFun := fun x i => (O i).mulVec x
        map_add' := fun x y => by funext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by funext i; simp [Matrix.mulVec_smul] }
    let K' : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) := Matrix.mulVecLin K
    have hker : LinearMap.ker T ≤ LinearMap.ker K' := by
      intro v hv
      simp only [LinearMap.mem_ker] at hv ⊢
      apply h v
      intro i
      exact congrFun (congrFun hv i |> fun e => e) |> fun _ => by
        have := congrFun hv i
        simpa [T] using this
    let L := (LinearMap.ker T).liftQ K' hker
    let D0 : LinearMap.range T →ₗ[ℝ] (Fin r → ℝ) := L ∘ₗ (T.quotKerEquivRange).symm.toLinearMap
    obtain ⟨D, hD⟩ := LinearMap.exists_extend D0
    refine ⟨D, fun x => ?_⟩
    have h1 := congrArg (fun f => f ⟨T x, LinearMap.mem_range_self T x⟩) hD
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [show (fun i => (O i).mulVec x) = T x from rfl, h1]
    have : (T.quotKerEquivRange).symm ⟨T x, LinearMap.mem_range_self T x⟩ = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [D0, this, L, K']
