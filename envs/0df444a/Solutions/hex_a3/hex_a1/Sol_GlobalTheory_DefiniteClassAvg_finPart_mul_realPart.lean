-- Prove2me | solution 1 for GlobalTheory.DefiniteClassAvg.finPart_mul_realPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:25:42.070507+00:00
-- url     : https://prove2.me/submissions/ad27dc1b-3b08-443b-a525-5262011a4cd5

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFundamentalDomainEqSumDoubleCosetAvg
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarOpenSubgroupVolumeInvEqRelIndex
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_b9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRightOfMem
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_DefiniteClassAvg_realPart_mem
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_DefiniteClassAvg_finPart_mem
import Theorems.hex_f0.hex_1a.Thm_GlobalTheory_DefiniteClassAvg_realPart_mul_finPart
import Theorems.hex_9f.hex_d3.Thm_Formalism_IndefR_Eqv_Act_comm_inf_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta Formalism.IndefR GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefiniteClassAvg
variable {D : D7}
namespace GlobalTheory.DefiniteClassAvg
theorem _root_.solution (V : HSp D) (y : GA D V) : finPart V y * realPart V y = y := by
  rw [← Eqv.Act.comm_inf_fin (realPart_mem V y) (finPart_mem V y)]
  exact realPart_mul_finPart V y
end GlobalTheory.DefiniteClassAvg
