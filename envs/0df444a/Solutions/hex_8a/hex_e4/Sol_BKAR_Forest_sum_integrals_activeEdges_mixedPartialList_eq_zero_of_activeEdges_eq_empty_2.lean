-- Prove2me | solution 2 for BKAR.Forest.sum_integrals_activeEdges_mixedPartialList_eq_zero_of_activeEdges_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:45:30.108717+00:00
-- url     : https://prove2.me/submissions/c3dc73f9-06ae-410d-83e6-abfb0afc954c

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_b9.hex_a6.Def_BKAR_ForestGraph
import Definitions.hex_c5.hex_4e.Def_BKAR_Differential
import Definitions.hex_99.hex_5b.Def_BKAR_OrderedExpansion
set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (F : Forest V) (es : List (Edge V)) (u : F.EdgeParam → ℝ)
    (ρ : (Edge V → ℝ) → ℝ) (a b : ℝ) (hF : F.activeEdges = ∅) :
    Finset.sum F.activeEdges
      (fun e => ∫ t in a..b,
        mixedPartialList (e :: es) ρ (F.interpWithFill u t)) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold F.interpWithFill; first | rfl | simp_all | ring | omega | grind | aesop)
