-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.rescaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:14:26.702411+00:00
-- url     : https://prove2.me/submissions/ff9faa98-f797-42b6-9b09-a382c46e520a

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (F Fx Fy : ℝ → ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ x y x' y' : ℝ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ x' → x' ≤ N → 0 ≤ y' → y' ≤ N →
      |F x' y' - F x y| ≤ L * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      Real.sqrt ((Fx x' y' - Fx x y) ^ 2 + (Fy x' y' - Fy x y) ^ 2) ≤
          L * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      |F x' y' - F x y - (Fx x y * (x' - x) + Fy x y * (y' - y))| ≤
          L / 2 * ((x' - x) ^ 2 + (y' - y) ^ 2)) :
    ∀ x y : Fin 2 → ℝ, InCube x → InCube y →
      |F (N * x 0) (N * x 1) / N - F (N * y 0) (N * y 1) / N| ≤ (N * L) * norm2 (x - y) ∧
      norm2 ((fun i : Fin 2 => if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) -
          (fun i : Fin 2 => if i = 0 then Fx (N * y 0) (N * y 1) else Fy (N * y 0) (N * y 1))) ≤
        (N * L) * norm2 (x - y) ∧
      |F (N * y 0) (N * y 1) / N - F (N * x 0) (N * x 1) / N -
          ∑ i : Fin 2, (if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) * (y i - x i)| ≤
        (N * L) / 2 * norm2 (y - x) ^ 2 := by
  intro x y hx hy
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have mem : ∀ z : Fin 2 → ℝ, InCube z → ∀ i, 0 ≤ (N : ℝ) * z i ∧ (N : ℝ) * z i ≤ N := by
    intro z hz i
    obtain ⟨h0, h1⟩ := hz i
    exact ⟨mul_nonneg hN0.le h0, by nlinarith⟩
  obtain ⟨x0a, x0b⟩ := mem x hx 0
  obtain ⟨x1a, x1b⟩ := mem x hx 1
  obtain ⟨y0a, y0b⟩ := mem y hy 0
  obtain ⟨y1a, y1b⟩ := mem y hy 1
  have hsq : ∀ a b c d : ℝ, Real.sqrt ((N * a - N * b) ^ 2 + (N * c - N * d) ^ 2) =
      N * Real.sqrt ((a - b) ^ 2 + (c - d) ^ 2) := by
    intro a b c d
    rw [show (N * a - N * b) ^ 2 + (N * c - N * d) ^ 2 = (N : ℝ) ^ 2 * ((a - b) ^ 2 + (c - d) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN0.le]
  have nxy : norm2 (x - y) = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    simp [norm2]
  have nyx : norm2 (y - x) = Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
    simp [norm2]
  have sym : Real.sqrt ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    congr 1; ring
  obtain ⟨h1, h2, h3⟩ := hF _ _ _ _ x0a x0b x1a x1b y0a y0b y1a y1b
  have hs0 : 0 ≤ Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [nxy, ← sub_div, abs_div, abs_of_pos hN0, div_le_iff₀ hN0, abs_sub_comm]
    have := h1; rw [hsq, sym] at this
    nlinarith [mul_nonneg (mul_nonneg hL hs0) (by linarith : (0:ℝ) ≤ N - 1)]
  · have e : norm2 ((fun i : Fin 2 => if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) -
          (fun i : Fin 2 => if i = 0 then Fx (N * y 0) (N * y 1) else Fy (N * y 0) (N * y 1))) =
        Real.sqrt ((Fx (N * y 0) (N * y 1) - Fx (N * x 0) (N * x 1)) ^ 2 +
          (Fy (N * y 0) (N * y 1) - Fy (N * x 0) (N * x 1)) ^ 2) := by
      simp only [norm2, Pi.sub_apply]; congr 1; simp; ring
    rw [e, nxy]
    have := h2; rw [hsq, sym] at this
    linarith
  · have e3 : F (N * y 0) (N * y 1) / N - F (N * x 0) (N * x 1) / N -
          ∑ i : Fin 2, (if i = 0 then Fx (N * x 0) (N * x 1) else Fy (N * x 0) (N * x 1)) * (y i - x i) =
        (F (N * y 0) (N * y 1) - F (N * x 0) (N * x 1) -
          (Fx (N * x 0) (N * x 1) * (N * y 0 - N * x 0) + Fy (N * x 0) (N * x 1) * (N * y 1 - N * x 1))) / N := by
      rw [Fin.sum_univ_two]; simp; field_simp
    have nn : norm2 (y - x) ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
      rw [nyx, Real.sq_sqrt (by positivity)]
    rw [e3, nn, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have := h3
    have q : (N * y 0 - N * x 0) ^ 2 + (N * y 1 - N * x 1) ^ 2 = (N : ℝ) ^ 2 * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by ring
    rw [q] at this
    nlinarith

