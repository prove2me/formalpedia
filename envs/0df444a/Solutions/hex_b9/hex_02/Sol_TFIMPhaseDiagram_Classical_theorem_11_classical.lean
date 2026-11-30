-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_11_classical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:13:14.225251+00:00
-- url     : https://prove2.me/submissions/05176736-21b5-4091-9599-f16b2abdfd23

import Theorems.hex_05.hex_90.Thm_TFIMPhaseDiagram_Classical_theorem_11_program
import Theorems.hex_c0.hex_a5.Thm_TFIMPhaseDiagram_Classical_theorem_12_tv

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open TFIMPhaseDiagram.Classical

theorem solution :
  ∃ (P : RAMProgram) (C d : ℕ), Admissible P ∧ 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ (h η : Fin n → ℝ), spectralWidth J * alpha (minField η) ≤ 1 →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ q : Query n,
      ∃ M : ℕ, 3 ≤ M ∧
        (M : ℝ) ≥ trotterConstant J h * ((trotterConstant J h + 1) * n + 2 * ∑ i, |η i|) / (ε / 4) ∧
        (M : ℝ) ≥ 15 * max ((n : ℝ) * (rowNorm J + maxField h + maxField η) / (ε / 2))
          (Real.sqrt (((n : ℝ) * (rowNorm J + maxField h + maxField η)) ^ 3 / (ε / 2))) ∧
        let input := encodeInput J h η ε δ q
        let budget := goalBudget C d J h η ε δ
        let output := ramOutput P input budget
        HaltsWithin P input budget ∧ Measurable output ∧
          1 - δ ≤ MatMulTimeLP.tapeLaw.real {ω | GoodOutput (ε / 2) q (output ω) (trotterTarget J h η M q)} := by
  obtain ⟨P, C, d, hP, hC, hmain⟩ := theorem_11_program
  refine ⟨P, C, d, hP, hC, ?_⟩
  intro n hn J hJ h η hcond
  exact hmain n hn J hJ h η hcond (fun M hM K w hK η0 hη0 hB lam h0 h1 hlt ε' he0 he1 t ht =>
    theorem_12_tv n M hn hM K w hK J hJ η0 hη0 hB lam h0 h1 hlt ε' he0 he1 t ht)
