-- Prove2me | solution 1 for BarnardSteinerbergerSharp.burchard_midpoint_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:51:17.152712+00:00
-- url     : https://prove2.me/submissions/c7a09633-a860-4830-9db3-23e2e69522b9

theorem solution (W Lmax l2 : Int)
    (hL : W < Lmax) (hL2 : Lmax < 2 * W) (hl2_pos : 0 < l2) (hl2_le : l2 ≤ Lmax) :
    let m := if Lmax ≤ W + l2 then Lmax else W + l2
    2 * W < W + m ∧ W + m < 2 * (W + l2) ∧ 2 * l2 < (W + m) + 2 * W := by
  dsimp only
  cases (inferInstance : Decidable (Lmax ≤ W + l2)) with
  | isTrue h =>
    simp only [h, ite_true]
    constructor
    · omega
    · constructor <;> omega
  | isFalse h =>
    simp only [h, ite_false]
    constructor
    · omega
    · constructor <;> omega
