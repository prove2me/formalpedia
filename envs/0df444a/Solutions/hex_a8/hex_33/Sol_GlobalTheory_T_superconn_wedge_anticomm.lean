-- Prove2me | solution 1 for GlobalTheory.T.superconn_wedge_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:24:15.859378+00:00
-- url     : https://prove2.me/submissions/03bbbc92-bf06-43f0-b5f4-decd758623a0

import Mathlib
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Theorems.hex_99.hex_ec.Thm_GlobalTheory_TorsionForm_Odd_superconn_wedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (k : Fin (n + n)) {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}, DifferentiableAt ℝ σ P → superconn τ h β u (fun Q => wedge (k.castAdd g) (σ Q)) P = -wedge (k.castAdd g) (superconn τ h β u σ P) := by
  first | exact @GlobalTheory.TorsionForm.Odd.superconn_wedge | exact GlobalTheory.TorsionForm.Odd.superconn_wedge | (intros; apply GlobalTheory.TorsionForm.Odd.superconn_wedge <;> assumption)
end _root_.GlobalTheory.T
