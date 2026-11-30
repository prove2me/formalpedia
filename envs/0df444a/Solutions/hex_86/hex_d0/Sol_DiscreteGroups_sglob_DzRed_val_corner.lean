-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.val_corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:31.421145+00:00
-- url     : https://prove2.me/submissions/9abbe003-7419-4911-bee7-b90dcc3b8b67

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Theorems.hex_8d.hex_4d.Thm_P2M_GlobalTheory_SmGL_val_emb__6050fcaf31c9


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
theorem _root_.solution {m : ℕ} (g : GL (Fin m) R) :
    (corner g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      Matrix.reindex (stdSum (rfl : m + 1 = m + 1)) (stdSum (rfl : m + 1 = m + 1))
        (fromBlocks (g : Matrix (Fin m) (Fin m) R) 0 0 ((1 : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R)) :=
  val_emb₂ (R := R) _ _
end DiscreteGroups.sglob.DzRed
