-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.near_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:28:52.062824+00:00
-- url     : https://prove2.me/submissions/ce6758b3-dcda-4fb4-aab9-dee92b00e930

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
import Theorems.hex_b9.hex_3b.Thm_GlobalTheory_FlagPoly_WallNear_bound_of_mem_span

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
theorem _root_.solution {V S M : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Finite M]
    (φ : S → V →ₗ[ℝ] ℝ) (ψ : M → V →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (e : ℝ), 0 ≤ e → (∀ s, |φ s v| ≤ e) →
      ∃ u : V, (∀ s, φ s u = 0) ∧ ∀ m, |ψ m (v - u)| ≤ C * e := by
  classical
  haveI := Fintype.ofFinite M
  set K : Submodule ℝ V := ⨅ s, LinearMap.ker (φ s) with hK
  obtain ⟨p, hp⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hmem : ∀ m, (ψ m) ∘ₗ (LinearMap.id - K.subtype ∘ₗ p) ∈ Submodule.span ℝ (Set.range φ) := by
    intro m
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have := LinearMap.congr_fun hp ⟨v, hv⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [this]
  choose C hC0 hC using fun m => bound_of_mem_span φ _ (hmem m)
  have hs : 0 ≤ ∑ m, C m := Finset.sum_nonneg fun m _ => hC0 m
  refine ⟨∑ m, C m + 1, by linarith, fun v e he h => ⟨p v, fun s => ?_, fun m => ?_⟩⟩
  · have := (p v).2
    exact (Submodule.mem_iInf _).1 this s
  · have h1 := hC m v e he h
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply,
      LinearMap.id_apply] at h1
    have h2 : C m ≤ ∑ m, C m := Finset.single_le_sum (fun m _ => hC0 m) (Finset.mem_univ m)
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) he)
end GlobalTheory.FlagPoly.WallNear
