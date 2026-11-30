-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.vertex_eq_of_mem_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:39.727399+00:00
-- url     : https://prove2.me/submissions/64039378-09c0-4b8e-ad12-3e0251bb6dc1

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Theorems.hex_70.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_vertex_eq_and_coordinate_eq_of_ne_zero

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
namespace NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
theorem _root_.solution
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (w v : StandardSimplex (p - 1))
    (h : s.realizationPoint w = t.realizationPoint v)
    (i : Fin (p - 1 + 1))
    (hi : w i ≠ 0) :
    t i = s i :=
  (vertex_eq_and_coordinate_eq_of_ne_zero hp s t w v h i hi).1
end NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
