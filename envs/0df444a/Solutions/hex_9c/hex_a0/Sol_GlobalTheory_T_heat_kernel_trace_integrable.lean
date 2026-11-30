-- Prove2me | solution 1 for GlobalTheory.T.heat_kernel_trace_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:32:25.580546+00:00
-- url     : https://prove2.me/submissions/e9c14fc2-3e34-4c04-811d-076d743381b4

import Mathlib
import Definitions.hex_24.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelTraceIntegrable
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_40.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelTraceIntegrableStatement
import Theorems.hex_4b.hex_e3.Thm_GlobalTheory_integrableOn_strN_heatKernel_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ} (β : Fin m → E) (b : E) (u : ℝ) (D : Set (Fl g)), IsLat M → IsAddFundamentalDomain M D volume → ∀ (K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext (m + m + g) →L[ℂ] Ext (m + m + g)), IsHeatKernel τ M j h β b u D K → IntegrableOn (fun x => strN (K 1 (per (τ b) x) (per (τ b) x))) D := by
  first | exact @GlobalTheory.integrableOn_strN_heatKernel_diag | exact GlobalTheory.integrableOn_strN_heatKernel_diag | (intros; apply GlobalTheory.integrableOn_strN_heatKernel_diag <;> assumption)
end _root_.GlobalTheory.T
