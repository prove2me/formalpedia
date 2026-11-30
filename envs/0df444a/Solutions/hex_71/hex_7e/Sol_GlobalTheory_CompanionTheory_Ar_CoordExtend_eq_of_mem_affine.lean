-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.eq_of_mem_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:51.412927+00:00
-- url     : https://prove2.me/submissions/8eddf656-69ca-4ec1-8b04-063a5a8542ec

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Theorems.hex_91.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_spec_germ_fromSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {C : Type} [Field C] (V : ValuationSubring C)
    (z₁ z₂ : Spec (CommRingCat.of V) ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (h₁ : centre z₁ ∈ U) (h₂ : centre z₂ ∈ U)
    (e : Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z₁ =
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z₂) : z₁ = z₂ := by
  obtain ⟨φ₁, e₁⟩ : ∃ φ, Spec.map φ ≫ hU.fromSpec = z₁ := ⟨_, spec_germ_fromSpec z₁ hU h₁⟩
  obtain ⟨φ₂, e₂⟩ : ∃ φ, Spec.map φ ≫ hU.fromSpec = z₂ := ⟨_, spec_germ_fromSpec z₂ hU h₂⟩
  subst e₁ e₂
  rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at e
  have e' := Spec.map_injective e
  have : φ₁ = φ₂ := by
    ext g
    exact congrArg (fun m => m.hom g) e'
  rw [this]
end GlobalTheory.CompanionTheory.Ar.CoordExtend
