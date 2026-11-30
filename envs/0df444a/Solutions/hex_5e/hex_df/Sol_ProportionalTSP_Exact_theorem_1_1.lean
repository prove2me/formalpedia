-- Prove2me | solution 1 for ProportionalTSP.Exact.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:52:58.110458+00:00
-- url     : https://prove2.me/submissions/c4d3d79c-061f-475d-8404-4909e14c3439

import Definitions.hex_aa.hex_37.Def_PropTSP_Glue
import Definitions.hex_6a.hex_12.Def_PropTSP_Comp
import Definitions.hex_e1.hex_fd.Def_PropTSP_P12b
import Definitions.hex_d1.hex_6d.Def_PropTSP_P3b
import Definitions.hex_70.hex_90.Def_PropTSP_P4b
import Definitions.hex_90.hex_9e.Def_PropTSP_P5b
open ProportionalTSP.Exact
open scoped Classical

theorem solution :
    ∃ P : RAM.Program, ∀ α : ℝ, 3/7 < α → α ≤ 1/2 →
      ∃ γ : ℝ, GammaValue α γ ∧ 0 < γ ∧ γ < 2 ∧
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∃ Cbit : ℝ, 0 < Cbit ∧ ∃ dbit ebit : ℕ,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), promised α G →
        ∃ t : ℕ, RAM.Halts P (graphInput G w) t ∧
          HeadlineOutput G w (RAM.run P (graphInput G w) t).out.reverse ∧
          (t : ℝ) ≤ C * (n+1)^d * γ^n) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℚ), promised α G →
        ∃ t : ℕ, RAM.Halts P (graphInput G w) t ∧
          HeadlineOutput G (fun e => (w e : ℝ)) (RAM.run P (graphInput G w) t).out.reverse ∧
          (RAM.bitTime P (graphInput G w) t : ℝ) ≤
            Cbit * (n+1)^dbit * (RAM.inputBits (graphInput G w)+1)^ebit * γ^n) :=
  PTSP.main_of_specs PTSP.mkProgram PTSP.compileReal_pf PTSP.compileRat_pf
    PTSP.phase1_pf PTSP.phase2_pf PTSP.phase3_pf PTSP.phase4_pf PTSP.phase5_pf
