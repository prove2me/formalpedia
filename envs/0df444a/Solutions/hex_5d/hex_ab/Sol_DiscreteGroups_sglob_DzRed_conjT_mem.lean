-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.conjT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:18:32.06525+00:00
-- url     : https://prove2.me/submissions/a7cc7023-e3ce-476b-99be-59c595cd8947

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_50.hex_9e.Thm_DiscreteGroups_sglob_DzRed_val_conjT
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {n : ℕ} {a : GL (Fin n) R} (ha : a ∈ unipB R (Fin n)) :
    longElt n R * GlobalTheory.CuspRep.invT n R a * (longElt n R)⁻¹ ∈ unipB R (Fin n) := by
  have h := (mem_unipB R).1 (inv_mem ha)
  refine (mem_unipB R).2 ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [val_conjT]
    exact h.1 _ _ (Fin.rev_lt_rev.2 hji)
  · rw [val_conjT]
    exact h.2 _
end DiscreteGroups.sglob.DzRed
