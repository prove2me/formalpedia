-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.invT_val_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:51:11.234381+00:00
-- url     : https://prove2.me/submissions/8e7668e1-50c4-4fe7-a91d-9230dbc25a29

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} (z : GL (Fin n) R) (i j : Fin n) :
    ((GlobalTheory.CuspRep.invT n R z : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      ((z⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) j i := rfl
end DiscreteGroups.sglob.DzFp
