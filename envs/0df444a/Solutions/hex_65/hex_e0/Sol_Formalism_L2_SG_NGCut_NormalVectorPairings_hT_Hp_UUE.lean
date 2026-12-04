-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.hT_Hp_UUE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:56.189504+00:00
-- url     : https://prove2.me/submissions/7e539c8c-1ca4-4d4a-b563-fa7e10d054f0

import Mathlib
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Definitions.hex_38.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_YvMemUUE
import Theorems.hex_92.hex_07.Thm_Formalism_L2_SG_NGCut_CorankRelation_hT_eq_zero_of_mem_Hp
import Theorems.hex_c8.hex_ef.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_swap
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap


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
theorem _root_.solution (Λ : Submodule (NumberField.RingOfIntegers E) S.V) (F : LFlag S r T) (F' : LFlag S r T')
    {h v : S.V} (hh : h ∈ Hp Λ F F') (hv : v ∈ UUE Λ F F') : S.hT h v = 0 := by
  rw [hT_swap v h, Formalism.L2.SG.NGCut.CorankRelation.hT_eq_zero_of_mem_Hp Λ F F' hh hv, star_zero]
end Formalism.L2.SG.NGCut.NormalVectorPairings
