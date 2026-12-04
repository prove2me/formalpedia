-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.mU_notMem_glPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:55.490034+00:00
-- url     : https://prove2.me/submissions/99a4df61-f3b0-491e-aa24-858739d7eb3b

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_4e.hex_e0.Thm_GlobalTheory_FlagMeas_Model_locSize_mU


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
theorem _root_.solution : mU ∉ glPart e2 W2 := fun h => by
  have := locSize_mU
  have h0 := h.1.2 0
  have h1 := h.1.2 1
  change (detOn (uMat mU) (W2 1) / detOn (uMat mU) (W2 0)) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) = 1 / 2 at this
  rw [h0, h1] at this
  norm_num at this
end GlobalTheory.LeviFactor.Model
