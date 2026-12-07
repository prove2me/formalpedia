-- Prove2me | solution 2 for ZhangYeung.restrictFirstFour_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:25.913905+00:00
-- url     : https://prove2.me/submissions/3dabba08-725a-450d-ba60-0a212c3c6a5d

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
