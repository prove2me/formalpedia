-- Prove2me | solution 1 for ArcKayles192.PSPACE.theorem_1_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Mr Robbins
-- created : 2026-11-23T03:33:14.051571+00:00
-- url     : https://prove2.me/submissions/da697844-aae0-43a2-9c95-ef035b3980ce

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_22.hex_b1.Def_ArcKayles192_PSPACE_ReductionInstance
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete
import Theorems.hex_5c.hex_42.Thm_ArcKayles192_PSPACE_reductionInstance_correct
import Theorems.hex_ab.hex_82.Thm_ArcKayles192_PSPACE_reductionInstance_polytime

open ArcKayles192.PSPACE
open OptimalQueuingComplexity.Restless

theorem solution : PolyReduces PosCNF.enc posCNF GraphInstance.enc arcKayles := by
  exact ⟨reductionInstance, reductionInstance_polytime, reductionInstance_correct⟩
