-- Prove2me | solution 1 for UpperTheory.V.Af.Sep.hasFixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:27.389942+00:00
-- url     : https://prove2.me/submissions/36e5443a-18f9-4fef-8972-9bc12e2fa3a1

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {G H V V' V'' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']
variable {σ σ' : ℂ ≃+* ℂ} {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {ρ'' : Representation ℂ G V''}
namespace UpperTheory.V.Af
namespace Sep
theorem _root_.solution (h : Sep σ ρ ρ') {U : Subgroup G} (hU : HasFixed ρ U) : HasFixed ρ' U := by
  obtain ⟨x, hx, hU⟩ := hU
  obtain ⟨p, -, h2, h3⟩ := h x hx
  exact ⟨p x, h3, fun u hu => by rw [← h2, hU u hu]⟩
end Sep
end UpperTheory.V.Af
