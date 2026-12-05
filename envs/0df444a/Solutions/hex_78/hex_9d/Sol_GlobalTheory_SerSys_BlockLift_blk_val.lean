-- Prove2me | solution 1 for GlobalTheory.SerSys.BlockLift.blk_val
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:27.297205+00:00
-- url     : https://prove2.me/submissions/273b8509-b17a-4968-9742-03804be926c4

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
import Theorems.hex_ce.hex_c4.Thm_GlobalTheory_SerSys_BlockLift_bm_isUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.BlockLift
open ValuativeRel Formalism.MainNotions.ArithmeticCylinders
variable {g : ℕ} [Fact g.Prime]
theorem solution (r t : ℕ) (h : Gn g r) : ((blk r t (r + t) h 1 : Gn g (r + t)) : Mt g (r + t)) = bm r t h := by
  show ((toG (bm r t h) : Gn g (r + t)) : Mt g (r + t)) = bm r t h
  unfold toG
  rw [dif_pos (bm_isUnit r t h)]
  exact IsUnit.unit_spec _
