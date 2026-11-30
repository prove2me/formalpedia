-- Prove2me | solution 1 for BookProof.ChapterA.prop5_antilinear
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-10-06T18:27:53.498388+00:00
-- url     : https://prove2.me/submissions/fa293ef2-7f70-4cd0-baa0-e461d7f543d4

-- Generated from ChapterA1Prop5.lean — theorem BookProof.ChapterA.prop5_antilinear
import Mathlib
import Definitions.hex_7e.hex_bd.Def_ChapterA1Prop5
import Definitions.hex_79.hex_42.Def_ChapterA
open BookProof.ChapterA

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]


open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace





attribute [local instance] InnerProductSpace.rclikeToReal

theorem solution (U : H₁ →ₗ⋆[ℂ] H₂) :
    (Function.Surjective U ∧ ∀ x, (inner ℂ (U x) (U x) : ℂ) = (inner ℂ x x : ℂ)) ↔
    (Function.Surjective U ∧ ∀ x, (inner ℝ (U x) (U x) : ℝ) = (inner ℝ x x : ℝ)) := by
  simp only [real_inner_eq_re_inner ℂ]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun x => congrArg Complex.re (h x)⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x => ?_⟩
    apply Complex.ext
    · exact h x
    · change RCLike.im (inner ℂ (U x) (U x)) = RCLike.im (inner ℂ x x)
      rw [inner_self_im, inner_self_im]

#print axioms solution

