-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.diffAbs_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:03:56.2858+00:00
-- url     : https://prove2.me/submissions/de59212c-71c3-4cf7-9e1f-82288eaffd5e

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (v : Valuation K NNReal) (σ : E →+* K) :
    0 < diffAbs v σ ∧ diffAbs v σ ≤ 1 ∧
      ∀ x ∈ differentIdeal ℤ (𝓞 E), v (σ (x : E)) ≤ diffAbs v σ := by
  have hle : ∀ x : 𝓞 E, v (σ (x : E)) ≤ 1 := fun x => by
    have hi : IsIntegral ℤ (σ (x : E)) := x.isIntegral_coe.map σ.toIntAlgHom
    have hi' : IsIntegral v.integer (σ (x : E)) := hi.tower_top
    exact (Valuation.integer.integers v).mem_of_integral hi'
  have hb : BddAbove (Set.range fun x : differentIdeal ℤ (𝓞 E) => v (σ ((x : 𝓞 E) : E))) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  have h3 : ∀ x ∈ differentIdeal ℤ (𝓞 E), v (σ (x : E)) ≤ diffAbs v σ :=
    fun x hx => le_ciSup hb ⟨x, hx⟩
  refine ⟨?_, ciSup_le fun x => hle x, h3⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  refine lt_of_lt_of_le ?_ (h3 x hx)
  rw [pos_iff_ne_zero, Valuation.ne_zero_iff, map_ne_zero]
  exact_mod_cast hx0
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
