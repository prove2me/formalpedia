-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.map_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:55:22.364983+00:00
-- url     : https://prove2.me/submissions/5bb105df-72ff-4c5d-a906-b63e8e313fc0

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_7a.hex_bb.Thm_DiscreteGroups_sglob_DzRed_val_invT
import Theorems.hex_2b.hex_28.Thm_DiscreteGroups_sglob_DzRed_val_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} (x : GL (Fin n) R) :
    GeneralLinearGroup.map f (GlobalTheory.CuspRep.invT n R x) = GlobalTheory.CuspRep.invT n S (GeneralLinearGroup.map f x) := by
  ext i j
  rw [val_map, val_invT, val_invT, show (GeneralLinearGroup.map f x)⁻¹ = GeneralLinearGroup.map f x⁻¹ from
    (map_inv _ x).symm, val_map]
  rfl
end DiscreteGroups.sglob.DzRed
