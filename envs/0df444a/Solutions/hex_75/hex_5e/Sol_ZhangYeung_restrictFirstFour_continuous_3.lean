-- Prove2me | solution 3 for ZhangYeung.restrictFirstFour_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:49.076096+00:00
-- url     : https://prove2.me/submissions/bb1bf497-c9aa-4677-922f-a11eb965e4a2

module
public import Definitions.hex_2f.hex_f1.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Basic
public import Definitions.hex_4c.hex_8b.Def_LeanPool_ZhangYeungInequality_EntropyRegion
set_option autoImplicit true
@[expose] public section
public section
open ZhangYeung
open MeasureTheory ProbabilityTheory
open scoped Topology
universe u
theorem solution {n : ℕ} (hn : 4 ≤ n) :
  Continuous (restrictFirstFour hn) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold restrictFirstFour; first | fun_prop | continuity | measurability | simp_all | aesop)
