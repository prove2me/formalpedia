-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.mapLF_fl_z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:25:52.48606+00:00
-- url     : https://prove2.me/submissions/7c832d00-d557-4c74-a3ee-811a9e86fcec

import Mathlib
import Definitions.hex_38.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_YvMemUUE
import Definitions.hex_04.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsomHTSymm
import Theorems.hex_c7.hex_df.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mapLF_fl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (L : LFlag S r T') :
    (mapLF γ L).fl.z = γ L.fl.z := by
  rw [mapLF_fl h]; rfl
end Formalism.L2.SG.NGCut.NormalVectorPairings
