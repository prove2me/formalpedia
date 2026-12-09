-- Prove2me | solution 1 for CartanSymmetricSpaceSync.oriented_gr_r3_small_angle_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:43:16.141674+00:00
-- url     : https://prove2.me/submissions/e0a3290e-c5e2-4729-8392-a5416a048e08

theorem solution (r d : Int) (hr : 3 ≤ r) (hdr : 3 ≤ d - r) :
    -((r - 2) * (d - r - 2)) < 0 ∧
    2 * (25 - 24 : Int) * (4 * 25 - 5 * 24) = -40 ∧ (-40 : Int) < 0 := by
  have h1 : 0 < r - 2 := by omega
  have h2 : 0 < d - r - 2 := by omega
  have h3 : 0 < (r - 2) * (d - r - 2) := Int.mul_pos h1 h2
  exact ⟨by omega, by decide, by decide⟩
