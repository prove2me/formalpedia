-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.isUnA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:10.624748+00:00
-- url     : https://prove2.me/submissions/c55a0619-e9a2-4db2-8a46-7c00bd5c2d7c

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
import Theorems.hex_9d.hex_a1.Thm_GlobalTheory_UnRepCheck_hermA_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution (c : E ≃ₐ[F] E) {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (g : Matrix (Fin n) (Fin n) (RA F E)) :
    IsUnA c G g ↔ gᵀ * fm F G * g.map (sg (FiniteAdeleRing (𝓞 F) F) c) = fm F G := by
  have key : ∀ x y, hermA c G (g *ᵥ x) (g *ᵥ y) =
      x ⬝ᵥ ((gᵀ * fm F G * g.map (sg (FiniteAdeleRing (𝓞 F) F) c)) *ᵥ (sg (FiniteAdeleRing (𝓞 F) F) c ∘ y)) := by
    intro x y
    have h1 : sg (FiniteAdeleRing (𝓞 F) F) c ∘ (g *ᵥ y) =
        g.map (sg (FiniteAdeleRing (𝓞 F) F) c) *ᵥ (sg (FiniteAdeleRing (𝓞 F) F) c ∘ y) := by
      funext i; simp [Matrix.mulVec, dotProduct]
    rw [hermA_eq, h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x gᵀ,
      Matrix.vecMul_transpose]
  constructor
  · intro h
    ext i j : 2
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [key, hermA_eq] at this
    have h2 : sg (FiniteAdeleRing (𝓞 F) F) c ∘ (Pi.single j 1 : Fin n → RA F E) = Pi.single j 1 := by
      funext k; by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h2] at this
    simpa using this
  · intro h x y
    rw [key, h, hermA_eq]
end GlobalTheory.UnRepCheck
