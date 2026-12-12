-- Prove2me | solution 1 for CovariantQECGeometry.single_level_ad_exact_lower_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:58:34.879766+00:00
-- url     : https://prove2.me/submissions/583a7435-6483-4afb-b243-0c6ad5bdbc7e

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K a b : Int) (hK : 2 ≤ K) (hb : 0 < b) :
    let numSqrtFe := a + (K - 1) * b
    let denSqrtFe := K * b
    (K * numSqrtFe - (K - 1) * denSqrtFe) ^ 2 = (K * a) ^ 2
    ∧ denSqrtFe - numSqrtFe = b - a
    ∧ 0 < denSqrtFe := by
  refine ⟨by grind, by grind, Int.mul_pos (by omega) hb⟩
