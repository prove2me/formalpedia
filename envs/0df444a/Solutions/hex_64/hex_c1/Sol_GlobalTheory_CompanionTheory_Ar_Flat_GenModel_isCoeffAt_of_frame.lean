-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.isCoeffAt_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:47:13.89674+00:00
-- url     : https://prove2.me/submissions/3eb92cfd-8f75-4ef6-a5b2-aa621c52e069

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_77.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_wedge_of_frame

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
theorem _root_.solution {A B : Lat ξ E} {p q : ℕ} {e : Fin p → E} {g : Fin q → E} {x : Cpt ξ}
    (he : A.IsFrameAt e x) (hg : B.IsFrameAt g x) {s t : Ω} (hs : s ≠ 0) (ht : t ≠ 0) :
    IsCoeffAt A B p q (s • exteriorPower.ιMulti Ω p e) (t • exteriorPower.ιMulti Ω q g) x (s / t) := by
  refine ⟨s⁻¹, t⁻¹, inv_ne_zero hs, inv_ne_zero ht, ?_, ?_, ?_⟩
  · rw [wedge_of_frame he, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · rw [wedge_of_frame hg, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · field_simp
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
