-- Prove2me | solution 1 for GlobalTheory.K4.Geo.mem_fixingSubgroup_adjoin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:58.637032+00:00
-- url     : https://prove2.me/submissions/e88e21e8-8a17-4399-a953-446a175192a9

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB
namespace GlobalTheory.K4.Geo
theorem _root_.solution {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (S : Set Ω)
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ x ∈ S, g x = x) : g ∈ (IntermediateField.adjoin k S).fixingSubgroup := by
  have hle : IntermediateField.adjoin k S ≤ IntermediateField.fixedField (fixingSubgroup (Ω ≃ₐ[k] Ω) S) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (mem_fixingSubgroup_iff _).1 hf x hx
  exact (IntermediateField.le_iff_le _ _).1 hle ((mem_fixingSubgroup_iff _).2 fun x hx => hg x hx)
end GlobalTheory.K4.Geo
