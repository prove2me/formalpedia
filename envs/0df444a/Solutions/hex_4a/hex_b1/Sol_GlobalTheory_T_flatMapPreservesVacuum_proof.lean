-- Prove2me | solution 1 for GlobalTheory.T.flatMapPreservesVacuum_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:55:12.958698+00:00
-- url     : https://prove2.me/submissions/64939b6b-486e-4377-9194-fb2e2e22d1b6

import Mathlib
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProofStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_55.hex_ca.Thm_GlobalTheory_FinPl_FlatVacuum_flatVac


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
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.FlatVac D := by
  first | exact @GlobalTheory.FinPl.FlatVacuum.flatVac | exact GlobalTheory.FinPl.FlatVacuum.flatVac | (intros; apply GlobalTheory.FinPl.FlatVacuum.flatVac <;> assumption)
end _root_.GlobalTheory.T
