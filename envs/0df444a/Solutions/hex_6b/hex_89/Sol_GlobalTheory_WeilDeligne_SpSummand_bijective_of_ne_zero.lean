-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SpSummand.bijective_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:58.64818+00:00
-- url     : https://prove2.me/submissions/a25fccf7-7f34-40ed-a859-506e54c9aa38

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_60.hex_ff.Thm_GlobalTheory_BijectiveIntertwining_bijective_of_intertwining
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {G V V' : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.WeilDeligne.SpSummand
theorem _root_.solution {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (hρ : ρ.IsIrreducible)
    (hρ' : ρ'.IsIrreducible) (F : V →ₗ[ℂ] V') (hF : ∀ g v, F (ρ g v) = ρ' g (F v)) (h0 : F ≠ 0) :
    Function.Bijective F := by
  first
  | (rename_i h_3 h_4 h_5 h_6 h_7; revert G V V' h_3 h_4 h_5 h_6 h_7 ρ ρ' hρ hρ' F hF h0; exact @_root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining)
  | exact @_root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining
  | exact _root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining
  | (apply _root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining <;> assumption)
  | (intros; apply _root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining <;> assumption)
  | (intros; apply @_root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.BijectiveIntertwining.bijective_of_intertwining ..)
end GlobalTheory.WeilDeligne.SpSummand
