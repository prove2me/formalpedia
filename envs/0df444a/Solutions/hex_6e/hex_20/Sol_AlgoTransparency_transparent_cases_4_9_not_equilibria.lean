-- Prove2me | solution 1 for AlgoTransparency.transparent_cases_4_9_not_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:46:34.950606+00:00
-- url     : https://prove2.me/submissions/4c1df642-d983-4aa7-864d-1c7e1e7c0923

import Mathlib
import Definitions.hex_94.hex_4f.Def_AlgoTransparency_Standing
import Definitions.hex_53.hex_17.Def_AlgoTransparency_IsTransparentEq

open AlgoTransparency

theorem solution (p : Params) (hp : Standing p) (CH CL : ℝ)
    (hCH : 0 < CH) (hHL : CH < CL) (hHR : CH ≠ p.R) (hLR : CL ≠ p.R)
    (qH qL : ℝ) (P : TState → ℝ) (h : IsTransparentEq p CH CL qH qL P) :
    (qH = 0 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 1) := by
  obtain ⟨⟨hθ0, hθ1⟩, -, ⟨hβ0, hβR, hRα⟩, ⟨-, hαR⟩, ⟨hβlo, -⟩⟩ := hp
  obtain ⟨⟨hqH0, hqH1⟩, ⟨hqL0, hqL1⟩, -, hH1, hH2, hL1, hL2, hfirm, -, -⟩ := h
  simp only [uImpT, uNotT] at hH1 hH2 hL1 hL2
  have hθα : p.θ * p.α < p.R := by rwa [lt_div_iff₀ hθ0, mul_comm] at hαR
  have hE := hfirm .E
  have hF := hfirm .F
  simp only [marginT, massHT, massLT] at hE hF
  rcases hqH1.lt_or_eq with hqH | hqH
  · -- qH < 1: H weakly prefers not improving, so L strictly does: qL = 0
    have hqL : qL = 0 := by
      by_contra hne
      have := hL1 (lt_of_le_of_ne hqL0 (Ne.symm hne))
      have := hH2 hqH
      linarith
    subst hqL
    rcases hqH0.lt_or_eq with hpos | hzero
    · exfalso
      have hPE : P .E = 0 := by
        refine (hE ?_).2 ?_
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hqH0) (le_of_lt hθ0)]
      have hPF : P .F = 1 := by
        refine (hF ?_).1 ?_
        · nlinarith [mul_pos hθ0 hpos]
        · nlinarith [mul_pos (mul_pos hθ0 hpos) (show 0 < p.α + p.β - p.R by linarith)]
      have := hH1 hpos
      have := hH2 hqH
      rw [hPE, hPF] at *
      exact hHR (by linarith)
    · exact Or.inl ⟨hzero.symm, rfl⟩
  · subst hqH
    rcases hqL1.lt_or_eq with hqL | hqL
    · rcases hqL0.lt_or_eq with hpos | hzero
      · exfalso
        have hPE : P .E = 0 := by
          have h1 : 0 < (1 - p.θ) * (1 - qL) := mul_pos (by linarith) (by linarith)
          refine (hE ?_).2 ?_
          · nlinarith
          · nlinarith [mul_pos h1 (show 0 < p.R by linarith)]
        have hPF : P .F = 1 := by
          refine (hF ?_).1 ?_
          · nlinarith
          · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hqL) (le_of_lt (sub_pos.2 hθ1))]
        have := hL1 hpos
        have := hL2 hqL
        rw [hPE, hPF] at *
        exact hLR (by linarith)
      · exact Or.inr (Or.inl ⟨rfl, hzero.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, hqL⟩)
