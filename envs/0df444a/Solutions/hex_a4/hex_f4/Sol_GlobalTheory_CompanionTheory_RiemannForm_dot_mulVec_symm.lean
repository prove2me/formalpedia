-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RiemannForm.dot_mulVec_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:29:35.30844+00:00
-- url     : https://prove2.me/submissions/fe123f32-4ef6-445c-bc1c-36f164a3ec27

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_57.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RiemannForm
namespace GlobalTheory.CompanionTheory.RiemannForm
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : Aᵀ = A) (a b : Fin g → ℝ) :
    a ⬝ᵥ A *ᵥ b = (A *ᵥ a) ⬝ᵥ b := by
  have h : a ᵥ* A = A *ᵥ a := by rw [← vecMul_transpose, hA]
  rw [dotProduct_mulVec, h]
end GlobalTheory.CompanionTheory.RiemannForm
