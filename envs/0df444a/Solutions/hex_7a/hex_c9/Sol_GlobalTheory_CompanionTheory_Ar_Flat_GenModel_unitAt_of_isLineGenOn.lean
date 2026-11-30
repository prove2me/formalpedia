-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unitAt_of_isLineGenOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:11.334956+00:00
-- url     : https://prove2.me/submissions/8ecd09ce-821c-4161-99e9-074af9e5eac0

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_d1.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_unitAt_div
import Theorems.hex_1f.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_isCoeffAt_smul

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
theorem _root_.solution {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {T : Set (Cpt ξ)}
    {c : Ω} (hc : c ≠ 0) (h : IsLineGenOn A B p q a b T) (h' : IsLineGenOn A B p q (c • a) b T)
    {x : Cpt ξ} (hx : x ∈ T) : unitAt ξ x c := by
  have h1 : IsCoeffAt A B p q (c • a) b x c := by
    have h2 := isCoeffAt_smul hc one_ne_zero (h.2.2 x hx)
    rwa [one_smul, mul_one, div_one] at h2
  have h3 := unitAt_div h'.1 h'.2.1 h1 (h'.2.2 x hx)
  rwa [div_one] at h3
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
