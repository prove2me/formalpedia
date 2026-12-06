-- Prove2me | solution 1 for AlgoTransparency.cases_6_8_not_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:53:42.29159+00:00
-- url     : https://prove2.me/submissions/c931e1c2-c4d2-4ccf-8606-5011f8e6c621

import Mathlib
import Definitions.hex_94.hex_4f.Def_AlgoTransparency_Standing
import Definitions.hex_f7.hex_6d.Def_AlgoTransparency_IsOpaqueEq

open AlgoTransparency

theorem solution :
    (∀ p : Params, Standing p → ∀ CH CL : ℝ, 0 < CH → CH < CL →
      ∀ (qH qL : ℝ) (P : OState → ℝ), IsOpaqueEq p CH CL qH qL P →
        ¬ (0 < qL ∧ qH < 1 ∧ (qH = 0 ∨ qL = 1))) ∧
    IsOpaqueEq ⟨1 / 2, 4 / 5, 1, 3 / 2, 13 / 20⟩ (1 / 10) (3 / 20) (28 / 33) (23 / 33)
      (fun S => match S with
        | .A => 11 / 12
        | .B => 1
        | .C => 0
        | .D => 1 / 6) := by
  refine ⟨?_, ?_⟩
  · intro p hp CH CL hCH hHL qH qL P h ⟨hqL, hqH, hcase⟩
    obtain ⟨⟨hθ0, hθ1⟩, ⟨hl0, hl1⟩, ⟨hβ0, hβR, hRα⟩, -, -⟩ := hp
    obtain ⟨⟨hqH0, hqH1⟩, ⟨hqL0, hqL1⟩, hP, -, -, hL1, -, hfirm, -, -, hoffC, -⟩ := h
    have hLi := hL1 hqL
    simp only [uLImpO, uLNotO] at hLi
    have hfA := hfirm .A
    have hfB := hfirm .B
    have hfC := hfirm .C
    have hfD := hfirm .D
    simp only [marginO, massHO, massLO] at hfA hfB hfC hfD hoffC
    obtain ⟨hA0, hA1⟩ := hP .A
    obtain ⟨hB0, hB1⟩ := hP .B
    obtain ⟨hC0, hC1⟩ := hP .C
    obtain ⟨hD0, hD1⟩ := hP .D
    have hR0 : 0 < p.R := by linarith
    have hL0 : 0 < 1 - p.θ := by linarith
    have hlam : 0 < p.lam := by linarith
    rcases hcase with rfl | rfl
    · -- qH = 0: B and D hold only L agents, the firm rejects them
      have hmD : 0 < (1 - p.θ) * p.lam * qL := by positivity
      have hPD : P .D = 0 := by
        refine (hfD (by nlinarith)).2 ?_
        nlinarith [mul_pos hmD (show 0 < p.R - p.β by linarith)]
      have hB : (1 - p.lam) * P .B = 0 := by
        rcases hl1.lt_or_eq with hl | hl
        · have hmB : 0 < (1 - p.θ) * (1 - p.lam) * qL :=
            mul_pos (mul_pos hL0 (by linarith)) hqL
          have hPB : P .B = 0 := by
            refine (hfB (by nlinarith)).2 ?_
            nlinarith [mul_pos hmB (show 0 < p.R - p.β by linarith)]
          rw [hPB, mul_zero]
        · rw [hl, sub_self, zero_mul]
      rw [hPD] at hLi
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hl1) hA0) hR0.le,
        mul_nonneg (mul_nonneg hlam.le hC0) hR0.le]
    · -- qL = 1: A holds only H agents, the firm hires it
      have hmA : 0 < p.θ * p.lam * (1 - qH) := mul_pos (mul_pos hθ0 hlam) (by linarith)
      have hPA : P .A = 1 := by
        refine (hfA (by nlinarith)).1 ?_
        nlinarith [mul_pos hmA (show 0 < p.α - p.R by linarith)]
      rw [hPA] at hLi
      rcases hl1.lt_or_eq with hl | hl
      · have hmC : 0 < p.θ * (1 - p.lam) * (1 - qH) :=
          mul_pos (mul_pos hθ0 (by linarith)) (by linarith)
        have hPC : P .C = 1 := by
          refine (hfC (by nlinarith)).1 ?_
          nlinarith [mul_pos hmC (show 0 < p.α - p.R by linarith)]
        rw [hPC] at hLi
        nlinarith [mul_le_mul_of_nonneg_left hB1 (mul_nonneg (sub_nonneg.2 hl1) hR0.le),
          mul_le_mul_of_nonneg_left hD1 (mul_nonneg hlam.le hR0.le)]
      · rw [hl] at hfD hLi
        have hPD : P .D = 0 := by
          refine (hfD (by nlinarith)).2 ?_
          nlinarith
        rw [hPD] at hLi
        nlinarith [mul_nonneg hC0 hR0.le]
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro S; cases S <;> norm_num
    all_goals
      first
      | (intro S; cases S <;> norm_num [marginO, massHO, massLO])
      | norm_num [uHImpO, uHNotO, uLImpO, uLNotO, massHO, massLO]
