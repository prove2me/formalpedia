-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.simplexIndex_stageIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:44.72907+00:00
-- url     : https://prove2.me/submissions/82cf4d3e-92bf-4d3f-9d45-d0f6b9e775b5

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
open MaximalFlagCode
variable {p : Nat}
theorem solution
    (hp : Nat.Prime p) (i : Fin (p - 1 + 1)) :
    simplexIndex hp (stageIndex hp i) = i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
