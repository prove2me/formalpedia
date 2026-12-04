-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Model.isInvForm_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:46.4957+00:00
-- url     : https://prove2.me/submissions/a6818a9c-5d84-4ce2-ab42-c60058d3cb9e

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution : IsInvForm (trivWt L n) (innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ) := by
  refine ⟨fun (x y : ℂ) => (inner_conj_symm x y).symm, fun (x : ℂ) hx => ?_, fun γ (x y : ℂ) => rfl⟩
  exact (re_inner_self_pos (𝕜 := ℂ) (x := x)).2 hx
end GlobalTheory.CoefDuty.Model
