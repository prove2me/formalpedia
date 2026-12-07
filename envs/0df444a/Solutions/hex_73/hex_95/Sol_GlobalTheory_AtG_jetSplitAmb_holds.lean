-- Prove2me | solution 1 for GlobalTheory.AtG.jetSplitAmb_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:11:40.632304+00:00
-- url     : https://prove2.me/submissions/9b11685e-b4d4-45a4-be55-1b7a1a0c6ac2

import Mathlib
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_44.hex_2d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundSplitPrime
import Theorems.hex_25.hex_42.Thm_Formalism_L2_Ker_Test_jetAtSplit_ambOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AtG
namespace GlobalTheory.AtG
theorem _root_.solution : JetSplitAmb := by
  intro D X s cc δ B χ cD hok hcc hδ hχ a b S N N' p _ ι hae hbe hN hN' hsN hsN' hdisc hcD hp hpd hLa π pE hπ hππ hS c' x hc' hpc hx m
  exact Formalism.L2.Ker.Test.jetAtSplit_ambOf s B χ cD hok hcc hδ hχ a b S N N' p ι hae hbe hN hN' hsN hsN' hdisc hcD hp hpd hLa π pE hπ hππ hS c' x hc' hpc hx m
end GlobalTheory.AtG
