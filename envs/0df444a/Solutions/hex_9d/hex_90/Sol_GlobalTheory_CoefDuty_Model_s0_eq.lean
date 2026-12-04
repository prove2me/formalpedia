-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Model.s0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:06:00.798125+00:00
-- url     : https://prove2.me/submissions/3afc4dec-2bb4-4840-acff-8c6c202d5340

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution (a : LocExt N₀ N₁ A₀ A₁ i₀ i₁) : N₀.s0 i₀ = N₁.s0 i₁ := by
  by_cases h : N₀.l i₀ = 2
  · rw [N₀.restNLevelExponent_of_two i₀ h, N₁.restNLevelExponent_of_two i₁ (a.l_eq ▸ h)]
  · rw [N₀.restNLevelExponent_of_odd i₀ h, N₁.restNLevelExponent_of_odd i₁ (a.l_eq ▸ h), a.l_eq]
end GlobalTheory.CoefDuty.Model
