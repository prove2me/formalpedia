-- Prove2me | solution 1 for GlobalTheory.EZ.pull_awChains_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:48.959624+00:00
-- url     : https://prove2.me/submissions/488a0839-a004-4872-8a59-16d45bc4350c

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalence
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperatorsStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCompShuffleHomotopicIdStatement
import Definitions.hex_b4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyHomotopyFormula
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialAlexanderWhitneyHomotopyEquivStatement
import Definitions.hex_2f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EilenbergZilberHomotopyEquivalence
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Theorems.hex_42.hex_c0.Thm_GlobalTheory_EtC_LevelCmp_cpull_bij_of_heq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open GlobalTheory GlobalTheory.EZ
universe u v
variable (R : Type) [CommRing R]
namespace GlobalTheory.EZ
theorem _root_.solution (X : SimplicialObject GlobalTheory.EtC.Spc) (I : GlobalTheory.EtC.Cx R) (k : ℤ) :
    Function.Bijective (GlobalTheory.EtC.cpull (awChains R X) I k) :=
  GlobalTheory.EtC.LevelCmp.cpull_bij_of_heq (ezEquiv R X) I k
end GlobalTheory.EZ
