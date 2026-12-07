-- Prove2me | solution 1 for GlobalTheory.TorsionGerm.curv_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:37:51.875959+00:00
-- url     : https://prove2.me/submissions/0b4f713f-69f7-40cb-93c5-317bd7b8bb75

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_TorsionGerm_superconn_congr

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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionGerm
theorem _root_.solution (h : Pt E g → ℝ) (β : Fin n → E) {b : E} (hτ : τ =ᶠ[𝓝 b] τ') (u : ℝ) :
    curv τ h β b u = curv τ' h β b u := by
  funext f z
  unfold curv
  refine superconn_congr h β u hτ ?_
  have h1 : ∀ᶠ P : Pt E g in 𝓝 (b, z), τ =ᶠ[𝓝 P.1] τ' :=
    (continuous_fst.tendsto ((b, z) : Pt E g)).eventually hτ.eventuallyEq_nhds
  filter_upwards [h1] with P hP
  exact superconn_congr h β u hP EventuallyEq.rfl
end GlobalTheory.TorsionGerm
