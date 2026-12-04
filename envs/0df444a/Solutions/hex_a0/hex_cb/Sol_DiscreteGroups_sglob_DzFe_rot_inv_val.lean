-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.rot_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:33.883675+00:00
-- url     : https://prove2.me/submissions/00e190ed-417e-44de-a1f1-95c0f1b85c68

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
import Theorems.hex_36.hex_cc.Thm_DiscreteGroups_sglob_DzFe_perm_apply_inv
import Theorems.hex_8d.hex_b5.Thm_DiscreteGroups_sglob_DzFe_rot_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution {m k : ℕ} (hk : k ≤ m) (i : Fin (m + 1)) :
    (i : ℕ) = (((finRotate (m + 1) ^ k)⁻¹ i : Fin (m + 1)) : ℕ) + k ∨
      (i : ℕ) + (m + 1) = (((finRotate (m + 1) ^ k)⁻¹ i : Fin (m + 1)) : ℕ) + k := by
  have := rot_val ((finRotate (m + 1) ^ k)⁻¹ i) k hk
  rwa [perm_apply_inv] at this
end DiscreteGroups.sglob.DzFe
