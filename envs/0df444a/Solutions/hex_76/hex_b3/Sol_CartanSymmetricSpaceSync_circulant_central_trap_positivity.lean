-- Prove2me | solution 1 for CartanSymmetricSpaceSync.circulant_central_trap_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:42:26.814052+00:00
-- url     : https://prove2.me/submissions/29e34146-bb3d-4e00-9c0d-768141a97022

theorem solution
    (w1 wr l1 lr : Int) (hw1 : 0 < w1) (hwr : 0 ≤ wr) (hl1 : 0 < l1) (hlr : 0 ≤ lr) :
    0 < w1 * l1 + wr * lr ∧ 0 < 1 + 2 * (w1 + wr) := by
  have h1 : 0 < w1 * l1 := Int.mul_pos hw1 hl1
  have h2 : 0 ≤ wr * lr := Int.mul_nonneg hwr hlr
  exact ⟨by omega, by omega⟩
