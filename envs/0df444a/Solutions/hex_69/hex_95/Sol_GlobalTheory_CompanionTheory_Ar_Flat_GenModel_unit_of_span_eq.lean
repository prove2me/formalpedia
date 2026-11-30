-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unit_of_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:03:36.315984+00:00
-- url     : https://prove2.me/submissions/f3651455-1082-4a7e-a204-5919bc78ec26

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {F : Type} [AddCommGroup F] [Module Ω F] {x : Cpt ξ} {a : F} (ha : a ≠ 0) {α α' : Ω}
    (h : Submodule.span (regAt ξ x) {α • a} = Submodule.span (regAt ξ x) {α' • a}) :
    ∃ u : regAt ξ x, α = u * α' := by
  have hmem : α • a ∈ Submodule.span (regAt ξ x) {α' • a} := by
    rw [← h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨u, ?_⟩
  rw [Subring.smul_def, smul_smul] at hu
  exact (smul_left_injective Ω ha hu).symm
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
