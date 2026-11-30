-- Prove2me | solution 1 for GlobalTheory.Refill.finite_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:41.936059+00:00
-- url     : https://prove2.me/submissions/1e9f940b-3945-44e3-ae5c-3c6ab7838bf9

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_Refill_finite_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.Refill
open Formalism.MainNotions.G
namespace GlobalTheory.Refill
theorem _root_.solution (D : D7) (B : ℕ) : {w : D.what₂.places.Pl | D.what₂.places.resChar w ≤ B}.Finite := by
  refine Set.Finite.subset ((Set.finite_Iic B).biUnion (fun p _ => finite_over D p)) ?_
  intro w hw
  exact Set.mem_biUnion (x := D.what₂.places.resChar w) hw rfl
end GlobalTheory.Refill
