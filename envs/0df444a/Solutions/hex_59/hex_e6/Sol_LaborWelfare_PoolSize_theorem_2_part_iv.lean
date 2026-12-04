-- Prove2me | solution 1 for LaborWelfare.PoolSize.theorem_2_part_iv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:35:43.911922+00:00
-- url     : https://prove2.me/submissions/ff520a85-b1d3-4a9b-802c-5b6395279ca2

import Mathlib
import Definitions.hex_5e.hex_45.Def_LaborWelfare_PoolSize_Setting
import Theorems.hex_07.hex_91.Thm_LaborWelfare_PoolSize_theorem_2
namespace LaborWelfare.PoolSize

open MeasureTheory Filter Topology

/-- Proof of Theorem 2, Part (iv), p. OA7: for `h > 0` the wage `w*` decreases in `N`. -/
theorem _root_.solution (M : Model) (hM : M.Std) (hh : 0 < M.h) (opt : ℝ → Outcome) (hopt : ∀ N, Nlow M < N → IsOptimal M N (opt N)) :
    StrictAntiOn (fun N => (opt N).w) (Set.Ioi (Nlow M)) := by
  first
  | exact ((((LaborWelfare.PoolSize.theorem_2 M hM opt (fun N => (fun hh1 => ((hopt N) hh1))))).2 hh)).1
  | (intros; exact ((((LaborWelfare.PoolSize.theorem_2 M hM opt (fun N => (fun hh1 => ((hopt N) hh1))))).2 hh)).1)
  | (apply LaborWelfare.PoolSize.theorem_2 <;> first | assumption | infer_instance)

end LaborWelfare.PoolSize
