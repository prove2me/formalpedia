-- Prove2me | solution 1 for GlobalTheory.FieldPair.dominates_iff_isLocalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:08.46303+00:00
-- url     : https://prove2.me/submissions/754a57d0-a2b2-41dc-9893-daed14a27f81

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_FieldPair_nonUnit_coe_iff
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
theorem _root_.solution {ρ : K →+* L} {B : Subring L} {O : Subring K} :
    Dominates ρ B O ↔ ∃ h : ∀ f ∈ O, ρ f ∈ B, IsLocalHom (ρ.restrict O B h) := by
  constructor
  · intro h
    refine ⟨fun f hf => (h f hf).1, ⟨fun a ha => ?_⟩⟩
    by_contra hn
    exact (nonUnit_coe_iff (ρ.restrict O B (fun f hf => (h f hf).1) a)).1
      ((h a a.2).2 ((nonUnit_coe_iff a).2 hn)) ha
  · rintro ⟨h, hl⟩ f hf
    refine ⟨h f hf, fun hn => (nonUnit_coe_iff (ρ.restrict O B h ⟨f, hf⟩)).2 fun hu => ?_⟩
    exact (nonUnit_coe_iff (⟨f, hf⟩ : O)).1 hn (hl.map_nonunit _ hu)
end GlobalTheory.FieldPair
