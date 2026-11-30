-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.convergesAt_trunc_Icc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:02.854065+00:00
-- url     : https://prove2.me/submissions/5c59f04d-cdcc-471f-8fd7-6a75639d7e38

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (a : ℤ → K) (M : ℕ) (ρ : ℝ) :
    ConvergesAt (trunc a (Set.Icc (-(M : ℤ)) M)) ρ := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Set.finite_Icc (-(M : ℤ)) M).compl_mem_cofinite] with n hn
  simp [trunc, Set.indicator_of_notMem hn]
end GroundTheory.PAdicHodge.Laurent
