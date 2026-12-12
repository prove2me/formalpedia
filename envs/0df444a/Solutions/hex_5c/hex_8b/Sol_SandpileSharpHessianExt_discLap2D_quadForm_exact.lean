-- Prove2me | solution 1 for SandpileSharpHessianExt.discLap2D_quadForm_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:16:21.77832+00:00
-- url     : https://prove2.me/submissions/4391730c-c745-4e3e-8427-f2c70cad2886

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution (α β γ b1 b2 : Int) (p : Int × Int) :
    discLap2D (quadForm2D α β γ b1 b2) p = 2 * (α + γ) := by
  rcases p with ⟨x, y⟩
  dsimp only [discLap2D, quadForm2D]
  have h1 : α * (x + 1) * (x + 1) + α * (x - 1) * (x - 1) - 2 * (α * x * x) = 2 * α := by
    have ha : α * (x + 1) * (x + 1) = α * x * x + 2 * (α * x) + α := by
      rw [Int.mul_add α x 1, Int.mul_one, Int.add_mul (α * x) α (x + 1),
          Int.mul_add (α * x) x 1, Int.mul_add α x 1, Int.mul_one]
      omega
    have hb : α * (x - 1) * (x - 1) = α * x * x - 2 * (α * x) + α := by
      rw [Int.mul_sub α x 1, Int.mul_one, Int.sub_mul (α * x) α (x - 1),
          Int.mul_sub (α * x) x 1, Int.mul_sub α x 1, Int.mul_one]
      omega
    omega
  have h2 : γ * (y + 1) * (y + 1) + γ * (y - 1) * (y - 1) - 2 * (γ * y * y) = 2 * γ := by
    have ha : γ * (y + 1) * (y + 1) = γ * y * y + 2 * (γ * y) + γ := by
      rw [Int.mul_add γ y 1, Int.mul_one, Int.add_mul (γ * y) γ (y + 1),
          Int.mul_add (γ * y) y 1, Int.mul_add γ y 1, Int.mul_one]
      omega
    have hb : γ * (y - 1) * (y - 1) = γ * y * y - 2 * (γ * y) + γ := by
      rw [Int.mul_sub γ y 1, Int.mul_one, Int.sub_mul (γ * y) γ (y - 1),
          Int.mul_sub (γ * y) y 1, Int.mul_sub γ y 1, Int.mul_one]
      omega
    omega
  have h3 : 2 * β * (x + 1) * y + 2 * β * (x - 1) * y = 2 * (2 * β * x * y) := by
    rw [Int.mul_add (2 * β) x 1, Int.mul_sub (2 * β) x 1, Int.mul_one,
        Int.add_mul (2 * β * x) (2 * β) y, Int.sub_mul (2 * β * x) (2 * β) y]
    omega
  have h4 : 2 * β * x * (y + 1) + 2 * β * x * (y - 1) = 2 * (2 * β * x * y) := by
    rw [Int.mul_add (2 * β * x) y 1, Int.mul_sub (2 * β * x) y 1, Int.mul_one]
    omega
  have h5 : 2 * b1 * (x + 1) + 2 * b1 * (x - 1) = 2 * (2 * b1 * x) := by
    rw [Int.mul_add (2 * b1) x 1, Int.mul_sub (2 * b1) x 1, Int.mul_one]
    omega
  have h6 : 2 * b2 * (y + 1) + 2 * b2 * (y - 1) = 2 * (2 * b2 * y) := by
    rw [Int.mul_add (2 * b2) y 1, Int.mul_sub (2 * b2) y 1, Int.mul_one]
    omega
  omega
