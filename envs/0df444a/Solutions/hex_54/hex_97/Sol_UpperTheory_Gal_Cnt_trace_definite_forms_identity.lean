-- Prove2me | solution 1 for UpperTheory.Gal.Cnt.trace_definite_forms_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T18:03:14.198726+00:00
-- url     : https://prove2.me/submissions/3152754c-aaa9-4604-b949-d2e482e9e2ca

import Mathlib
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsSumEqDefinitePairsSum
import Definitions.hex_72.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkWeightedFixedPointDefinitePairOddOfCounts
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_38.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieModelBaseChangeMap
import Definitions.hex_d8.hex_45.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexCountRegularMarkedPoints
import Definitions.hex_80.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_DefiniteTraceForms_WeightedCountDefiniteUnitary
import Theorems.hex_1b.hex_27.Thm_GlobalTheory_LKDef_trace_definite_forms_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Cnt
namespace UpperTheory.Gal.Cnt
theorem _root_.solution : GlobalTheory.LKDef.TraceDefinitePairsEqAutomorphicTrace := GlobalTheory.LKDef.trace_definite_forms_identity
end UpperTheory.Gal.Cnt
