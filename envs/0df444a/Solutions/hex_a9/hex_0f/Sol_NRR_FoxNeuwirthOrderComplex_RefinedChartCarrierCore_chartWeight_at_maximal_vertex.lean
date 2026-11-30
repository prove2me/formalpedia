-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.chartWeight_at_maximal_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:34.69496+00:00
-- url     : https://prove2.me/submissions/9f94189a-9bad-475e-bf35-3b79e5f5c396

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Theorems.hex_3e.hex_d8.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_maximal_raw_index_eq_of_vertex_eq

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
    (w : StandardSimplex (p - 1))
    (i : Fin (p - 1 + 1)) :
    t.chartWeight w (s i) = if t i = s i then w i else 0 := by
  classical
  unfold Simplex.chartWeight
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ hji
  rw [if_neg]
  intro hjc
  exact hji (maximal_raw_index_eq_of_vertex_eq hp t s hjc)
end NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
