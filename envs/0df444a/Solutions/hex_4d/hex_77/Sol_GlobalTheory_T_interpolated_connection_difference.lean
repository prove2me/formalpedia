-- Prove2me | solution 1 for GlobalTheory.T.interpolated_connection_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:55.363971+00:00
-- url     : https://prove2.me/submissions/e9aa038a-d8d4-4eaf-b614-1f2689b99ca7

import Mathlib
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_a8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifferenceStatement
import Theorems.hex_19.hex_07.Thm_GlobalTheory_InterpDiff_form_conn_interp_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}, MContDiffAt 1 H₀ z → MContDiffAt 1 H z → DifferentiableAt ℝ s z → IsUnit (H₀ z).det → IsUnit (H z).det → IsUnit (interp H₀ H s z).det → ∀ (ξ : ι → ℂ) (v w : n → ℂ), form (interp H₀ H s z) ((conn (interp H₀ H s) z ξ - conn H₀ z ξ) *ᵥ v) w = (s z : ℂ) * form (H z) ((conn H z ξ - conn H₀ z ξ) *ᵥ v) w + GlobalTheory.del (fun x => (s x : ℂ)) z ξ * (form (H z) v w - form (H₀ z) v w) := by
  first | exact @GlobalTheory.InterpDiff.form_conn_interp_sub | exact GlobalTheory.InterpDiff.form_conn_interp_sub | (intros; apply GlobalTheory.InterpDiff.form_conn_interp_sub <;> assumption)
end _root_.GlobalTheory.T
