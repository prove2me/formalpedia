-- Prove2me | solution 1 for PIQnLT.chatL_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:37:38.08198+00:00
-- url     : https://prove2.me/submissions/f4788a11-75a6-4595-b243-78b4e2e4c84e

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f1.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_LzConjTranspose
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Theorems.hex_98.hex_7e.Thm_PIQnLT_chatL_lev
import Theorems.hex_f0.hex_84.Thm_PIQnLT_pos_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PIQnLT
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (hL : LevHom)
include hL
namespace PIQnLT
theorem _root_.solution {t₁ t₂ : ℕ} (h : t₁ = t₂) (pos₁ : Fin t₁ → Fin (2 * (i + r') + k + 1))
    (pos₂ : Fin t₂ → Fin (2 * r' + k + 1)) (hpos : ∀ j, pos₁ j = levPos k i r' (pos₂ (Fin.cast h j))) (u : ℂ)
    (a β : Matrix (Fin (2 * (i + r') + k + 1)) (Fin (2 * (i + r') + k + 1)) ℂ → Fin t₁ → ℂ)
    (a' β' : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ → Fin t₂ → ℂ)
    (F : Matrix (Fin (2 * (i + r') + k + 1)) (Fin (2 * (i + r') + k + 1)) ℂ → E)
    (x : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ)
    (ha : ∀ j, a (ιLev k i r' x) j = a' x (Fin.cast h j)) (hb : ∀ j, β (ιLev k i r' x) j = β' x (Fin.cast h j)) :
    chatL (Formalism.FourierDecayAlt.Q.EH k (i + r')) pos₁ u a β F (ιLev k i r' x) =
      chatL (Formalism.FourierDecayAlt.Q.EH k r') pos₂ u a' β' (fun y => F (ιLev k i r' y)) x := by
  subst h
  have hp : pos₁ = levPos k i r' ∘ pos₂ := pos_comp pos₁ pos₂ hpos
  subst hp
  exact chatL_lev hL pos₂ u a β a' β' F x (funext fun j => ha j) (funext fun j => hb j)
end PIQnLT
