-- Prove2me | solution 1 for IDPDilation.theorem_21_shifted_reformulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:27:31.235531+00:00
-- url     : https://prove2.me/submissions/004f09a6-31b8-451a-8bd6-c344343a7583

import Mathlib

theorem solution {mR mZ k nR nZ : ℕ}
    (XR : Matrix (Fin mR) (Fin nR) ℝ) (YR : Matrix (Fin k) (Fin nR) ℝ)
    (YZ : Matrix (Fin k) (Fin nZ) ℤ) (XZ : Matrix (Fin mZ) (Fin nZ) ℤ)
    (bR : Fin mR → ℝ) (bstar : Fin k → ℝ) (bZ : Fin mZ → ℤ)
    (xR : Fin nR → ℝ) (xZ : Fin nZ → ℤ) :
    (XR.mulVec xR = bR ∧
        YR.mulVec xR + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar ∧
        XZ.mulVec xZ = bZ) ↔
      ∃ y : Fin k → ℤ, -y + YZ.mulVec xZ = 0 ∧ XZ.mulVec xZ = bZ ∧
        XR.mulVec xR = bR ∧ YR.mulVec xR = bstar - fun i => (y i : ℝ) := by
  have hc : (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) =
      fun i => ((YZ.mulVec xZ i : ℤ) : ℝ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [hc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨YZ.mulVec xZ, by simp, h3, h1, ?_⟩
    rw [← h2]
    funext i
    simp
  · rintro ⟨y, hy, h3, h1, h2⟩
    have hyz : YZ.mulVec xZ = y := by
      have := congrArg (fun v => v + y) hy
      simpa [add_comm] using this
    refine ⟨h1, ?_, h3⟩
    rw [h2, hyz]
    funext i
    simp
