-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.bound_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:33.473968+00:00
-- url     : https://prove2.me/submissions/2faa769a-49c9-4d24-81af-186c8030bf5c

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
namespace GlobalTheory.FlagPoly.WallNear
theorem _root_.solution {V S : Type*} [AddCommGroup V] [Module ℝ V] (φ : S → V →ₗ[ℝ] ℝ)
    (f : V →ₗ[ℝ] ℝ) (hf : f ∈ Submodule.span ℝ (Set.range φ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : V) (e : ℝ), 0 ≤ e → (∀ s, |φ s v| ≤ e) → |f v| ≤ C * e := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨1, zero_le_one, fun v e _ h => by simpa using h s⟩
  | zero => exact ⟨0, le_rfl, fun v e _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC, h1⟩ := hx
    obtain ⟨D, hD, h2⟩ := hy
    refine ⟨C + D, by positivity, fun v e he h => ?_⟩
    have := h1 v e he h
    have := h2 v e he h
    have := abs_add_le (x v) (y v)
    simp only [LinearMap.add_apply]
    linarith
  | smul a x _ hx =>
    obtain ⟨C, hC, h1⟩ := hx
    refine ⟨|a| * C, by positivity, fun v e he h => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 v e he h) (abs_nonneg a)
end GlobalTheory.FlagPoly.WallNear
