-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.glPart_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:54:07.364952+00:00
-- url     : https://prove2.me/submissions/b1c305f8-14c4-42c3-869f-65c4fd5c03f0

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_3c.hex_a6.Thm_GlobalTheory_LeviFactor_Model_glPart_inf_uPart
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_LeviFactor_uPart_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
namespace GlobalTheory.LeviFactor.Model
theorem _root_.solution {j : Fin 0 → ℕ} {W : Flag n 0} (hW : IsIsoFlag ε j W) : glPart ε W = ⊥ := by
  have h := glPart_inf_uPart hW
  rwa [show W (Fin.last 0) = ⊥ from hW.1, uPart_bot, inf_top_eq] at h
end GlobalTheory.LeviFactor.Model
