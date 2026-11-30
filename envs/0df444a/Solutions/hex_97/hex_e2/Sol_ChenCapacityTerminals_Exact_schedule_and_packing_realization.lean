-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.schedule_and_packing_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:37.012783+00:00
-- url     : https://prove2.me/submissions/32c479d8-fd91-47c7-96f9-9630c9f916a6

import Definitions.hex_1f.hex_e6.Def_CCT_SPC_U26
import Definitions.hex_72.hex_92.Def_ChenCapacityTerminals_Exact_RootedHeadline

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution
    (hterm :
      ∃ C : ℝ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ TerminalTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
          TerminalParameters G r d L b t →
          (∃ c, LegalConstruction G.network r d L b t c) ∧
          ∀ c, LegalConstruction G.network r d L b t c →
            TerminalShape C G.network r d L b t c)
    (hpin :
      ∃ C : ℝ, ∃ k : ℕ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ PinningTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ),
          TerminalParameters G r d L (indegreeMass G.network r)
            (separatorThreshold G.network d) →
          (∃ c, LegalConstruction G.network r d L
            (indegreeMass G.network r) (separatorThreshold G.network d) c) ∧
          ∀ c, LegalConstruction G.network r d L
            (indegreeMass G.network r) (separatorThreshold G.network d) c →
            PinningShape C k G.network r d L c)
    (hbatch :
      (∃ O, LawfulExactOracle O) ∧
      ∃ (P : ExactProgram) (C : ℝ) (k B : ℕ),
        0 < C ∧ 0 < B ∧ BatchAlgorithm P C k B)
    (horacle : ∃ O, LawfulWordOracle O) :
    ∃ P : WordProgram, RootedHeadlineReduction P :=
  spfinal_main hterm horacle
