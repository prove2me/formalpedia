-- Prove2me | solution 1 for GlobalTheory.Refill.inst_fill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:19.234161+00:00
-- url     : https://prove2.me/submissions/0d6d9814-8d27-46e9-9f44-52f50afa9b02

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill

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
variable {D : D7}
namespace GlobalTheory.Refill
theorem _root_.solution (L : SizeData₂ D) (K : Consts) (Ce : ℝ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (τ : D.what₂.Tau)
    (z : Bool × HH D) (h : (D.eTau τ : D.R.GG) = plGG D z) : fill (inst L K Ce) (bL L) j z = wj D j τ := by
  have hτ : tauPl D z = τ := by
    unfold tauPl
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext h.symm
  unfold fill
  show _ + offC L j z = _
  unfold offC wPl
  rw [if_pos hj, hτ]
  ring
end GlobalTheory.Refill
