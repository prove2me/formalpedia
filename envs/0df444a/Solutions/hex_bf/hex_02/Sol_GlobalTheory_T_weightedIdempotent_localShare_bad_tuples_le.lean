-- Prove2me | solution 1 for GlobalTheory.T.weightedIdempotent_localShare_bad_tuples_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:59:26.751319+00:00
-- url     : https://prove2.me/submissions/7b5e72f0-9d09-4f42-a27b-c767f38f4291

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLe
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_44.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLeStatement
import Theorems.hex_c6.hex_84.Thm_GlobalTheory_PropWU_propW_eUk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ), (∀ k, ψ₀ k ≠ 1) → admLq D → TieAdmG D → 100 ≤ D.R.r → (∀ k : Fin 2, 2 ^ 12 ≤ D.host.g k) → ∀ (k : Fin 2) (S : Finset (Tup D k)), (∀ t ∈ S, ¬ goodAt D k t) → locShare D (fun k _ => eUk D k (ψ₀ k)) k S ≤ 3 * (D.R.f : ℝ) / (D.host.g k : ℝ) + 23 * (D.R.f : ℝ) * Real.log (D.host.g k : ℝ) / Real.sqrt (D.host.g k : ℝ) + 2 * (D.R.f : ℝ) * (D.R.m : ℝ) * (1 / (4 * ((min D.host.q D.host.d : ℕ) : ℝ)) + (1 + Real.log (D.R.r : ℝ)) / ((D.host.g k : ℝ) - 1)) + (D.R.r : ℝ) / 2 * (7 / 8 : ℝ) ^ D.R.f + Real.exp (-(D.R.f : ℝ) / (5 * Real.log (D.R.r : ℝ))) := by
  first | exact @GlobalTheory.PropWU.propW_eUk | exact GlobalTheory.PropWU.propW_eUk | (intros; apply GlobalTheory.PropWU.propW_eUk <;> assumption)
end _root_.GlobalTheory.T
