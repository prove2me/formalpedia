-- Prove2me | solution 1 for P2M_CompanionTheory_Lime_T3_norm_mul_near__99d3b2ee63a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:48:02.763498+00:00
-- url     : https://prove2.me/submissions/932f500b-7412-4063-9b19-1edcfb34c869

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
open scoped Matrix.Norms.Frobenius
namespace CompanionTheory.Lime.T3
theorem _root_.solution {x M : Matrix (Fin m) (Fin m) ℂ} {a : ℝ} (hx : ‖x - 1‖ ≤ a) : ‖M * x‖ ≤ (1 + a) * ‖M‖ := by
  calc ‖M * x‖ = ‖M + M * (x - 1)‖ := by congr 1; noncomm_ring
    _ ≤ ‖M‖ + ‖M‖ * ‖x - 1‖ := (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ _ := by nlinarith [norm_nonneg M]
end CompanionTheory.Lime.T3
