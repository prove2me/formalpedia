-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.connForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:16.731042+00:00
-- url     : https://prove2.me/submissions/b087abe5-6cc9-48a0-b635-1404ee4e8584

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_TorsionForm_Pullback_wedge_zero
import Theorems.hex_f2.hex_ec.Thm_GlobalTheory_TorsionForm_Pullback_contr_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (b v : E) : connForm τ b v (0 : Ext (n + n + g)) = 0 := by
  simp [connForm, contr_zero, wedge_zero]
end GlobalTheory.TorsionForm.Pullback
