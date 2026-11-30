-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.corner_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:05.424133+00:00
-- url     : https://prove2.me/submissions/8d9f9802-8099-4482-a779-e6066ee8302b

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_27.hex_9b.Thm_DiscreteGroups_sglob_DzRed_corner_cs_cs
import Theorems.hex_c2.hex_a1.Thm_DiscreteGroups_sglob_DzRed_corner_last_cs
import Theorems.hex_aa.hex_e9.Thm_DiscreteGroups_sglob_DzRed_corner_last_last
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
theorem _root_.solution {m : ℕ} {b : GL (Fin m) R} (hb : b ∈ unipB R (Fin m)) : corner b ∈ unipB R (Fin (m + 1)) := by
  have h := (mem_unipB R).1 hb
  refine (mem_unipB R).2 ⟨fun i j hji => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hji (lt_irrefl _)
      | cast j => exact corner_last_cs b j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hji (not_lt.2 (Fin.le_last _))
      | cast j => rw [corner_cs_cs]; exact h.1 i j (Fin.castSucc_lt_castSucc_iff.1 hji)
  · induction i using Fin.lastCases with
    | last => exact corner_last_last b
    | cast i => rw [corner_cs_cs]; exact h.2 i
end DiscreteGroups.sglob.DzRed
