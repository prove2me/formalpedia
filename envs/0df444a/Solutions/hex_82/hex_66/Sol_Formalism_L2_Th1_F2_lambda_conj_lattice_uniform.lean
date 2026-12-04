-- Prove2me | solution 1 for Formalism.L2.Th1.F2.lambda_conj_lattice_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:47.625349+00:00
-- url     : https://prove2.me/submissions/d3b0474e-e4dd-49af-8c62-43bea19489ad

import Definitions.hex_0d.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqInvHolds
import Definitions.hex_52.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_Status
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Theorems.hex_6f.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_ComplexMultiplicationLFunction_cmConjSet_holds
import Theorems.hex_14.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_uniqInv_holds
import Theorems.hex_48.hex_59.Thm_Formalism_L2_Th1_F2_lambda_conj_lattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
variable [Fact _root_.Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.CMConjSetF]
namespace Formalism.L2.Th1.F2
theorem _root_.solution : LamConjLat0 := fun D => lambda_conj_lattice_holds D uniqInv_holds (ComplexMultiplicationLFunction.cmConjSet_holds D)
end Formalism.L2.Th1.F2
