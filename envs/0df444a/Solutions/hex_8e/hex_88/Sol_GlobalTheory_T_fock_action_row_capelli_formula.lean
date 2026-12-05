-- Prove2me | solution 1 for GlobalTheory.T.fock_action_row_capelli_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:57.859427+00:00
-- url     : https://prove2.me/submissions/d53b097c-9b8e-4986-b5fe-09ef20010892

import Mathlib
import Definitions.hex_15.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormula
import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_8e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionRowCapelliFormulaStatement
import Theorems.hex_51.hex_57.Thm_GlobalTheory_LowIrr_fockAct2_posOnly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (f : Formalism.BasicNotions.TH.Pol P Q R S), (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) → (∀ c d : Fin R, Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inl c) (.inl d)) f = GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d f + (if c = d then (((P : ℂ) - Q) / 2) else 0) • f) ∧ (∀ c d : Fin S, Formalism.BasicNotions.TH.fockAct2 P Q R S (Formalism.BasicNotions.TH.Eab (.inr c) (.inr d)) f = GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d f + (if c = d then (((Q : ℂ) - P) / 2) else 0) • f) := by
  first | exact @GlobalTheory.LowIrr.fockAct2_posOnly | exact GlobalTheory.LowIrr.fockAct2_posOnly | (intros; apply GlobalTheory.LowIrr.fockAct2_posOnly <;> assumption)
