-- Prove2me | solution 3 for GroundTheory.PAdicHodge.FrobeniusLift.unitOrdPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:18:34.24231+00:00
-- url     : https://prove2.me/submissions/228ad867-f877-42dd-bc3f-6bbcd1660519

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.FrobeniusLift
variable (F : FrobeniusLift K)
theorem solution (d : ℕ) : F.unitOrdPow d = F.unitOrd.pow d := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold F.unitOrdPow; try unfold F.unitOrd.pow; first | rfl | omega | ring | norm_num | simp_all | grind)
