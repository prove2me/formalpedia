-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ToricBasis.mulVec_eq_zero_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:26.566058+00:00
-- url     : https://prove2.me/submissions/0fc2ee81-2584-4446-9377-8c7f61d2c814

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Theorems.hex_22.hex_c8.Thm_GlobalTheory_CompanionTheory_ToricBasis_cast_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis
namespace GlobalTheory.CompanionTheory.ToricBasis
theorem _root_.solution {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : (A.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) (h : v ⬝ᵥ A *ᵥ v = 0) :
    A *ᵥ v = 0 := by
  have h1 : star (fun i => (v i : ℝ)) ⬝ᵥ (A.map (fun x : ℤ => (x : ℝ))) *ᵥ
      (fun i => (v i : ℝ)) = 0 := by
    rw [GlobalTheory.CompanionTheory.ToricBasis.cast_quad, h, Int.cast_zero]
  have h2 := (hA.dotProduct_mulVec_zero_iff _).mp h1
  funext i
  have h3 := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h3 ⊢
  exact_mod_cast h3
end GlobalTheory.CompanionTheory.ToricBasis
