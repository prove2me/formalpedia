-- Prove2me | solution 1 for GlobalTheory.T.sections_finite_flat_rank_of_isFinite_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:55.481764+00:00
-- url     : https://prove2.me/submissions/1054f5b2-256c-441d-8095-fd8651b62ccb

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlat
import Mathlib
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_sections_finite_flat_rank_of_finite_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X T : Scheme.{0}) (p : X ⟶ T) [IsFinite p] [Flat p] (r : ℕ), (∀ t, p.finrank t = r) → ∀ (U : T.Opens), IsAffineOpen U → letI := (p.app U).hom.toAlgebra; Module.Finite Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧ Module.Flat Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧ ∀ q : PrimeSpectrum Γ(T, U), Module.rankAtStalk Γ(X, p ⁻¹ᵁ U) q = r := by
  first | (exact @GlobalTheory.sections_finite_flat_rank_of_finite_flat) | (exact GlobalTheory.sections_finite_flat_rank_of_finite_flat) | (intros; apply GlobalTheory.sections_finite_flat_rank_of_finite_flat  <;> assumption)
end _root_.GlobalTheory.T
