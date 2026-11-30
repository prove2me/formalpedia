-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.liso_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:46.049807+00:00
-- url     : https://prove2.me/submissions/b947d286-4a8f-4802-8331-eeca036ef7be

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} (Λ : Submodule (𝓞 E) S.V)
    (o : 𝓞 E) {v : S.V} (hv : v ∈ Λ) : (o : E) • v ∈ Λ := by
  have h : (o : E) • v = o • v := algebraMap_smul E o v
  rw [h]
  exact Λ.smul_mem o hv
end Formalism.MainNotions.BridgeLemma
