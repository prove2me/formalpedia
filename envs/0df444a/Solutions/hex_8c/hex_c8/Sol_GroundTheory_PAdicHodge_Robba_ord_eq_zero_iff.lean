-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.ord_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:47:46.902216+00:00
-- url     : https://prove2.me/submissions/7dbad6aa-4ddc-4a1a-bc2b-54e97bbfb62c

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree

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
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (u : (Robba K)ˣ) : ord u = 0 ↔ norm1 (u : Robba K) = 1 := by
  constructor
  · intro h; rw [gaussNorm_eq_zpow_ord, h, zpow_zero]
  · intro h; exact ord_eq_of_norm1_eq (by rw [h, zpow_zero])
end GroundTheory.PAdicHodge.Robba
