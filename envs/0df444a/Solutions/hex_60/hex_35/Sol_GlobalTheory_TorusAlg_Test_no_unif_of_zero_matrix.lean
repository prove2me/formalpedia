-- Prove2me | solution 1 for GlobalTheory.TorusAlg.Test.no_unif_of_zero_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:12.44424+00:00
-- url     : https://prove2.me/submissions/ebd5e6e6-8b7a-4d7f-b571-ee422f55bf15

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
open GlobalTheory GlobalTheory.TorusAlg GlobalTheory.TorusAlg.Test
namespace GlobalTheory.TorusAlg.Test
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} (u : HolUnif A L 1) :
    ¬ ∀ z, z ∈ u.Λ ↔ ∃ m n : Fin 1 → ℤ,
      z = (fun i => (m i : ℂ)) + (0 : Matrix (Fin 1) (Fin 1) ℂ).mulVec (fun i => (n i : ℂ)) := by
  intro h
  let φ : (Fin 1 → ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.proj 0
  have hle : Submodule.span ℝ (u.Λ : Set (Fin 1 → ℂ)) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨m, n, rfl⟩ := (h z).1 hz
    simp [φ]
  rw [u.full] at hle
  have := hle (show (fun _ => Complex.I : Fin 1 → ℂ) ∈ ⊤ from trivial)
  simp [φ] at this
end GlobalTheory.TorusAlg.Test
