-- Prove2me | solution 1 for P2M_GlobalTheory_T_eq_zero_on_KC_of_eq_zero_on_Kset__81e5b02e51f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:50:55.413139+00:00
-- url     : https://prove2.me/submissions/5c89e9f7-4189-42ae-8b15-78e44c8de1b5

import Mathlib
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKset
import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqZeroOnKCOfEqZeroOnKsetStatement
import Theorems.hex_41.hex_2d.Thm_GlobalTheory_Dec_KCIdent_eq_zero_on_KC_of_eq_zero_on_Kset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (F : Matrix (Fin n) (Fin n) ℂ → E), DifferentiableOn ℂ (fun y : Fin n → Fin n → ℂ => F (Matrix.of y)) {y | Matrix.of y ∈ GlobalTheory.Dec.KC ε} → (∀ k ∈ Formalism.REAL.Kset ε, F k = 0) → ∀ y ∈ GlobalTheory.Dec.KC ε, F y = 0 := by
  first | exact @GlobalTheory.Dec.KCIdent.eq_zero_on_KC_of_eq_zero_on_Kset | exact GlobalTheory.Dec.KCIdent.eq_zero_on_KC_of_eq_zero_on_Kset | (intros; apply GlobalTheory.Dec.KCIdent.eq_zero_on_KC_of_eq_zero_on_Kset <;> assumption)
end _root_.GlobalTheory.T
