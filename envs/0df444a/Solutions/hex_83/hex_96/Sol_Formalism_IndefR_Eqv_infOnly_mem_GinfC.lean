-- Prove2me | solution 1 for Formalism.IndefR.Eqv.infOnly_mem_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:34:16.973488+00:00
-- url     : https://prove2.me/submissions/cf635fff-2d65-4558-866f-2f5b1eb42761

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_00.hex_6c.Thm_Formalism_IndefR_Eqv_famH_mem_GinfC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (h : GA D V) : infOnly D V h ∈ GinfC V := famH_mem_GinfC D V _ _
end Formalism.IndefR.Eqv
