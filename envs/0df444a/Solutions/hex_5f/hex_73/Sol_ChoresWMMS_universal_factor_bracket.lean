-- Prove2me | solution 1 for ChoresWMMS.universal_factor_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:56:05.38103+00:00
-- url     : https://prove2.me/submissions/e4d671c5-f7cc-4664-8a67-81871e98a46c

import Theorems.hex_fa.hex_07.Thm_ChoresWMMS_theorem_4_e
import Theorems.hex_3b.hex_2b.Thm_ChoresWMMS_exists_alpha_star_eps_wmms

open ChoresWMMS

theorem solution :
    Real.exp 1 ≤ sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ∧
    sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ≤
      sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) := by
  set G := {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} with hG
  set αs := sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) with hαs
  have hmemG : ∀ ε : ℝ, 0 < ε → αs + ε ∈ G := by
    intro ε hε n m _ I hI
    exact ChoresWMMS.exists_alpha_star_eps_wmms ε hε I hI
  have hlow : ∀ α ∈ G, Real.exp 1 ≤ α := by
    intro α hα
    by_contra hlt
    push Not at hlt
    obtain ⟨n, m, hn, I, hI, -, -, hno⟩ := ChoresWMMS.theorem_4_e ((Real.exp 1 - α) / 2) (by linarith)
    obtain ⟨A, hA⟩ := @hα n m hn I hI
    exact hno A α (by linarith) hA
  have hne : G.Nonempty := ⟨αs + 1, hmemG 1 one_pos⟩
  have hbdd : BddBelow G := ⟨Real.exp 1, fun α hα => hlow α hα⟩
  refine ⟨le_csInf hne hlow, ?_⟩
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  have := csInf_le hbdd (hmemG (ε / 2) (by linarith))
  linarith
