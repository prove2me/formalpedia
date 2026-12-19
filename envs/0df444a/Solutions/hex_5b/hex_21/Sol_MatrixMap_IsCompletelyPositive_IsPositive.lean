-- Prove2me | solution 1 for MatrixMap.IsCompletelyPositive.IsPositive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:40.758078+00:00
-- url     : https://prove2.me/submissions/b74140a9-2a67-46f3-a570-6b5a7d11948c

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
open MatrixMap
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
open MatrixMap.IsCompletelyPositive

theorem solution {Φ : MatrixMap I J ℂ}
    (hΦ : IsCompletelyPositive Φ) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (Φ M).PosSemidef := by
  let M1 : Matrix (Fin 1 × I) (Fin 1 × I) ℂ := fun p q => M p.2 q.2
  have hM1 : M1.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨?_, ?_⟩
    · ext p q
      simpa [M1, Matrix.conjTranspose_apply] using congrFun (congrFun hM.1 p.2) q.2
    · intro x
      let y : I → ℂ := fun i => x (0, i)
      have heq : star x ⬝ᵥ M1 *ᵥ x = star y ⬝ᵥ M *ᵥ y := by
        simp [dotProduct, Matrix.mulVec, M1, y, Fintype.sum_prod_type]
      rw [heq]
      exact hM.2 y
  have h1 := hΦ 1 M1 hM1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1 ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    simpa [M1, Matrix.conjTranspose_apply] using congrFun (congrFun h1.1 (0, i)) (0, j)
  · intro x
    let y : Fin 1 × J → ℂ := fun p => x p.2
    have heq : star x ⬝ᵥ (Φ M) *ᵥ x =
        star y ⬝ᵥ (fun (p q : Fin 1 × J) => Φ (fun a b => M1 (p.1, a) (q.1, b)) p.2 q.2) *ᵥ y := by
      simp [dotProduct, Matrix.mulVec, M1, y, Fintype.sum_prod_type]
    rw [heq]
    exact h1.2 y
