-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T35_boundary_A2_km0_two_square_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:08:05.941196+00:00
-- url     : https://prove2.me/submissions/85cbc1af-da80-41c4-aa66-96accea88c2f

theorem solution (s y : Int) :
    let B := 4 * (s * s) - 2 * s + 1
    let C := 2 * s * (2 * s + 1)
    B * (B * (y * y) - 2 * C * y + 16 * (s * s)) =
    (B * y - C) * (B * y - C) + 12 * ((s * s) * ((2 * s - 1) * (2 * s - 1))) := by
  intro B C
  have h1 : B * (B * (y * y) - 2 * C * y + 16 * (s * s)) - (B * y - C) * (B * y - C) =
            16 * (B * (s * s)) - C * C := by
    have sq1 : (B * y - C) * (B * y - C) = (B * B) * (y * y) - 2 * (B * C * y) + C * C := by
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : B * y * (B * y) = (B * B) * (y * y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc y B y, Int.mul_comm y B, Int.mul_assoc B y y, ← Int.mul_assoc B B]
      have e2 : B * y * C = B * C * y := by rw [Int.mul_assoc, Int.mul_comm y C, ← Int.mul_assoc]
      have e3 : C * (B * y) = B * C * y := by rw [← Int.mul_assoc, Int.mul_comm C B]
      rw [e1, e2, e3]; omega
    rw [sq1]
    simp only [Int.mul_add, Int.mul_sub]
    have f1 : B * (B * (y * y)) = (B * B) * (y * y) := (Int.mul_assoc B B (y * y)).symm
    have f2 : B * (2 * C * y) = 2 * (B * C * y) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm B 2, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc B C y]
    have f3 : B * (16 * (s * s)) = 16 * (B * (s * s)) := by rw [← Int.mul_assoc, Int.mul_comm B 16, Int.mul_assoc]
    rw [f1, f2, f3]; omega
  have h2 : 16 * (B * (s * s)) - C * C = 12 * ((s * s) * ((2 * s - 1) * (2 * s - 1))) := by
    have hC : C * C = (s * s) * (4 * ((2 * s + 1) * (2 * s + 1))) := by
      simp only [C]
      have e1 : 2 * s * (2 * s + 1) * (2 * s * (2 * s + 1)) =
                (2 * s * (2 * s)) * ((2 * s + 1) * (2 * s + 1)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (2 * s + 1) (2 * s), Int.mul_comm (2 * s + 1) (2 * s),
            Int.mul_assoc (2 * s) (2 * s + 1), ← Int.mul_assoc (2 * s)]
      have e2 : 2 * s * (2 * s) = 4 * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
      rw [e1, e2, Int.mul_comm 4 (s * s), Int.mul_assoc]
    have h16B : 16 * (B * (s * s)) = (s * s) * (16 * B) := by
      rw [Int.mul_comm B (s * s), ← Int.mul_assoc, Int.mul_comm 16 (s * s), Int.mul_assoc]
    have hRHS : 12 * ((s * s) * ((2 * s - 1) * (2 * s - 1))) =
                (s * s) * (12 * ((2 * s - 1) * (2 * s - 1))) := by
      rw [← Int.mul_assoc, Int.mul_comm 12 (s * s), Int.mul_assoc]
    rw [hC, h16B, hRHS, ← Int.mul_sub]
    congr 1
    have sqp : (2 * s + 1) * (2 * s + 1) = 4 * (s * s) + 4 * s + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have e : 2 * s * (2 * s) = 4 * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
      rw [e]; omega
    have sqm : (2 * s - 1) * (2 * s - 1) = 4 * (s * s) - 4 * s + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      have e : 2 * s * (2 * s) = 4 * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s 2, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
      rw [e]; omega
    simp only [B]; rw [sqp, sqm]; omega
  omega
