-- Prove2me | solution 1 for GlobalTheory.intInert_of_complexMultiplication_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:51:06.326514+00:00
-- url     : https://prove2.me/submissions/5986f9a0-d07c-4848-995e-e9c7a14d275e

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_3c.hex_bd.Def_Formalism_LocalToGlobal_InertKernelTheory_KernelsIntegralInert
import Definitions.hex_02.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntInertOfComplexMultiplicationCondition
import Theorems.hex_5c.hex_70.Thm_Formalism_L2_KerInert_kernels_integral_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.L2.Th1.CM.CM2 → Formalism.L2.KerInert.IntInert :=
  fun h => by
    haveI : Fact Formalism.L2.Th1.CM.CM2 := ⟨h⟩
    exact Formalism.L2.KerInert.kernels_integral_inert
end GlobalTheory
