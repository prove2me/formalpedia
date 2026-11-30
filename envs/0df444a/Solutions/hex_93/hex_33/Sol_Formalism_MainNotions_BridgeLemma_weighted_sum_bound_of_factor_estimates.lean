-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.weighted_sum_bound_of_factor_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:25.12716+00:00
-- url     : https://prove2.me/submissions/28ac7670-06b5-4fbf-bbcd-d4a83403b2f5

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_b8.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_weighted_cauchy_schwarz_chain
import Theorems.hex_01.hex_40.Thm_Formalism_MainNotions_BesselShellMomentBounds_wPt_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (O : NGObj D u u') {S G1 cc p B2 B3 B4 : ℝ} {MM : ℝ≥0∞}
    (hG1 : 0 ≤ G1) (hcc : 0 ≤ cc) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4) (hg : 0 ≤ gaG D)
    (h1 : StepClass O S) (h24 : StepMean O G1 cc p) (hB : StepB O p B2 MM)
    (h7b : ∑' γ : PtB D u u', ENNReal.ofReal (ThB.wPt D γ.1)⁻¹ ≤ ENNReal.ofReal B3)
    (hM : ENNReal.ofReal (gaG D * cc) * MM ≤ ENNReal.ofReal B4) :
    gaG D * S ≤ G1 * B2 * B3 * B4 := by
  have hw : ∀ γ : PtB D u u', 0 < ThB.wPt D γ.1 := fun γ => BesselShellMomentBounds.wPt_pos D γ.1
  have hch := weighted_cauchy_schwarz_chain O.wC O.t O.a O.nu O.Jsq (fun γ => ENNReal.ofReal (ThB.wPt D γ.1))
    (fun γ => ENNReal.ofReal (G1 * cc * (ptWeightG D (rhoReal D) (Lat.Tu D u) (Lat.Tu D u') γ.1.1 *
      ThB.normWt D (Lat.Tu D u) (Lat.Tu D u') γ.1 ^ p)))
    (fun γ => (ENNReal.ofReal_pos.2 (hw γ)).ne') (fun γ => ENNReal.ofReal_ne_top) h1.2 h24
  have e1 : ∀ γ : PtB D u u', (ENNReal.ofReal (ThB.wPt D γ.1))⁻¹ = ENNReal.ofReal (ThB.wPt D γ.1)⁻¹ :=
    fun γ => (ENNReal.ofReal_inv_of_pos (hw γ)).symm
  have e2 : ∀ γ : PtB D u u', ENNReal.ofReal (ThB.wPt D γ.1) *
      ENNReal.ofReal (G1 * cc * (ptWeightG D (rhoReal D) (Lat.Tu D u) (Lat.Tu D u') γ.1.1 *
        ThB.normWt D (Lat.Tu D u) (Lat.Tu D u') γ.1 ^ p)) * O.Jsq γ =
      ENNReal.ofReal (G1 * cc) * (ENNReal.ofReal (ThB.wPt D γ.1 *
        ptWeightG D (rhoReal D) (Lat.Tu D u) (Lat.Tu D u') γ.1.1 *
        ThB.normWt D (Lat.Tu D u) (Lat.Tu D u') γ.1 ^ p) * O.Jsq γ) := by
    intro γ
    rw [ENNReal.ofReal_mul (mul_nonneg hG1 hcc), mul_assoc (ThB.wPt D γ.1), ENNReal.ofReal_mul (hw γ).le]
    ring
  simp_rw [e1, e2] at hch
  rw [ENNReal.tsum_mul_left] at hch
  have hfin : ENNReal.ofReal (gaG D * S) ≤ ENNReal.ofReal (G1 * B2 * B3 * B4) := by
    calc ENNReal.ofReal (gaG D * S) = ENNReal.ofReal (gaG D) * ENNReal.ofReal S := ENNReal.ofReal_mul hg
      _ ≤ ENNReal.ofReal (gaG D) * (ENNReal.ofReal B3 * (ENNReal.ofReal (G1 * cc) * (ENNReal.ofReal B2 * MM))) :=
          mul_le_mul' le_rfl ((h1.1.trans hch).trans (mul_le_mul' h7b (mul_le_mul' le_rfl hB)))
      _ = ENNReal.ofReal G1 * ENNReal.ofReal B2 * ENNReal.ofReal B3 * (ENNReal.ofReal (gaG D * cc) * MM) := by
          rw [ENNReal.ofReal_mul hG1, ENNReal.ofReal_mul hg]; ring
      _ ≤ ENNReal.ofReal G1 * ENNReal.ofReal B2 * ENNReal.ofReal B3 * ENNReal.ofReal B4 := mul_le_mul' le_rfl hM
      _ = ENNReal.ofReal (G1 * B2 * B3 * B4) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
end Formalism.MainNotions.BridgeLemma
