-- Prove2me | solution 2 for ZhangYeung.FWitness_eq_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:54.491586+00:00
-- url     : https://prove2.me/submissions/dda935f3-a915-4c37-99bc-943c8964227c

module
public import Definitions.hex_4c.hex_8b.Def_LeanPool_ZhangYeungInequality_EntropyRegion
public import Definitions.hex_c8.hex_43.Def_LeanPool_ZhangYeungInequality_Theorem3
public import Definitions.hex_a5.hex_bf.Def_LeanPool_ZhangYeungInequality_Theorem4
set_option autoImplicit true
@[expose] public section
public section
open ZhangYeung
open MeasureTheory ProbabilityTheory
open scoped Topology ZhangYeungPFR
universe u
theorem solution (S : Finset (Fin 4)) :
    FWitness S = (FWitnessℚ S : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
