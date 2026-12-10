-- Prove2me | solution 1 for GlobalTheory.T.threeOrbits_gluedCore_atPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:19:55.265886+00:00
-- url     : https://prove2.me/submissions/bb9ddaf5-bc9b-4514-ae45-b3bb83d3ac55

import Mathlib
import Definitions.hex_23.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThreeOrbitsGluedCoreAtPlace
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_00.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThreeOrbitsGluedCoreAtPlaceStatement
import Theorems.hex_10.hex_8a.Thm_GlobalTheory_FinPl_orbitGlued


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.OrbitGlued D := by
  first | exact @GlobalTheory.FinPl.orbitGlued | exact GlobalTheory.FinPl.orbitGlued | (intros; apply GlobalTheory.FinPl.orbitGlued <;> assumption)
end _root_.GlobalTheory.T
