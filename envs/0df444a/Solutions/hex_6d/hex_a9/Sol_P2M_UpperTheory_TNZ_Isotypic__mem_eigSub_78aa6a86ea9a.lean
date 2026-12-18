-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__mem_eigSub_78aa6a86ea9a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T10:30:57.968922+00:00
-- url     : https://prove2.me/submissions/cf39e6af-1f4b-45f9-a3b8-7f559fae2a29

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution {R : Γ →* Module.End ℂ V} {χ : Γ →* ℂˣ} {v : V} :
    v ∈ eigSub R χ ↔ ∀ g, R g v = (χ g : ℂ) • v := Iff.rfl
end UpperTheory.TNZ.Isotypic₂
