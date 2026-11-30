-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:04:59.723623+00:00
-- url     : https://prove2.me/submissions/70bf52b6-4d9e-4e88-919e-d3ff07045481

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution [CharZero A] (α β γ : A) (hα : α ≠ 0) : ∃ c c' : A, c ≠ c' ∧
    (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) ∧ (c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3) ∧
    γ + c * β + c * c * α ≠ 0 ∧ γ + c' * β + c' * c' * α ≠ 0 := by
  by_cases h0 : γ + 0 * β + 0 * 0 * α = 0 <;> by_cases h1 : γ + 1 * β + 1 * 1 * α = 0 <;>
    by_cases h2 : γ + 2 * β + 2 * 2 * α = 0 <;> by_cases h3 : γ + 3 * β + 3 * 3 * α = 0
  all_goals first
    | exact absurd (show α = 0 by linear_combination (1/2 : A) * h0 - h1 + (1/2 : A) * h2) hα
    | exact absurd (show α = 0 by linear_combination (1/2 : A) * h1 - h2 + (1/2 : A) * h3) hα
    | exact absurd (show α = 0 by linear_combination (1/3 : A) * h0 - (1/2 : A) * h1 + (1/6 : A) * h3) hα
    | exact absurd (show α = 0 by linear_combination (1/6 : A) * h0 - (1/2 : A) * h2 + (1/3 : A) * h3) hα
    | exact ⟨0, 1, by norm_num, by norm_num, by norm_num, h0, h1⟩
    | exact ⟨0, 2, by norm_num, by norm_num, by norm_num, h0, h2⟩
    | exact ⟨0, 3, by norm_num, by norm_num, by norm_num, h0, h3⟩
    | exact ⟨1, 2, by norm_num, by norm_num, by norm_num, h1, h2⟩
    | exact ⟨1, 3, by norm_num, by norm_num, by norm_num, h1, h3⟩
    | exact ⟨2, 3, by norm_num, by norm_num, by norm_num, h2, h3⟩
end GlobalTheory.RegSS.UComm
