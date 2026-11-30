-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_locFreeLattice_readings_differ_6b630bb1f91a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:40.356674+00:00
-- url     : https://prove2.me/submissions/e50fda04-b022-422c-ba02-8e6e93781b27

import Mathlib
import Definitions.hex_83.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_StatementsGluing
import Definitions.hex_b7.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_LocallyFreeSpreadHyp
import Definitions.hex_91.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_AddBlockPullbackOfChartBundlePullback
import Theorems.hex_f2.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_sqrtTwoLattice_firstReading_b9fe8b2632a1
import Theorems.hex_5a.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_not_isLocFreeLattice_sqrtTwo_8b6afcb03e0e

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo
open IndefiniteRowSideFullHecke.Antisym
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution :
    ∃ L : Submodule zTwo ℝ,
      (Module.Finite zTwo L ∧ Module.Projective zTwo L ∧ Submodule.span ℝ (L : Set ℝ) = ⊤) ∧
      ∀ r, ¬ IsLocFreeLattice (locPrimeTo chartOne 2) r L.toAddSubgroup :=
  ⟨sqrtTwoLattice, sqrtTwoLattice_firstReading, not_isLocFreeLattice_sqrtTwo⟩
end GroundTheory.Heights₂.Heights
