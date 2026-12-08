-- Prove2me | solution 2 for Kyprianou.Ch10.Round6.child_certtheorem10_1_conservative
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T04:52:19.785147+00:00
-- url     : https://prove2.me/submissions/2519a15b-07b6-40d9-9c29-22ac951e0816

import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The guarded Theorem 10.1 obligation: the conclusion of Theorem 10.1 under
the conservative hypothesis.

The card `result_10_1_conservative` cannot be imported here, because its
preamble drags in the guarded `_rep` chain, which clashes with the original
chain.  The clash is avoided by importing the unguarded Proved donor
`Kyprianou.Ch10.Draft.result_10_1` instead: the guarded source type
`theorem10_1_source_type_conservative` is the unguarded source type
`theorem10_1_source_type` with one extra hypothesis, `ConservativePopulation Y`,
which is discarded here because the conclusion does not use it.  The
conservativity hypothesis is therefore satisfied. -/
theorem solution : Kyprianou.Ch10.certTheorem10_1_conservative := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y hB hM hC hCons
  exact (Kyprianou.Ch10.Draft.result_10_1 : Kyprianou.Ch10.StageD1Certificates.certTheorem10_1) Ω m Y hB hM hC
