-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.QuotUniq.lintegral_eq_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:33:10.716442+00:00
-- url     : https://prove2.me/submissions/9481594a-a052-4ee3-92d7-9581d212ea22

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_07.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientInvariantMeasurability_MeasurableAvgS
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_82.hex_f2.Thm_PI_QuotInvW_avgS_mm
import Theorems.hex_dd.hex_91.Thm_PI_QuotInvW_avgS_ne_zero
import Theorems.hex_f3.hex_99.Thm_PI_QuotInvW_measurable_avgS
import Theorems.hex_c7.hex_87.Thm_PI_QuotInvW_weil
import Theorems.hex_cd.hex_35.Thm_PI_QuotInvW_weil_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.QuotUniq
open Formalism.QuantumDeterminants Formalism.MainNotions.S
open PI PI.QuotInvW
variable {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} {μG μS ν ν' : Measure (MtM m)}
namespace Formalism.MainNotions.S.Pv.QuotUniq
theorem _root_.solution (h : QuotientSetting G S μG μS ν) {ρ : MtM m → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ0 : ∀ x, ρ x ≠ 0) (hρi : ∫⁻ x, ρ x ∂μG ≠ ⊤) {F : MtM m → ℝ≥0∞} (hF : Measurable F)
    (hFi : ∀ s ∈ S, ∀ x : MtM m, Matrix.of x ∈ G → F (mm s x) = F x) :
    ∫⁻ x, F x ∂ν = ∫⁻ x, F x * (avgS μS ρ x)⁻¹ * ρ x ∂μG := by
  have : SigmaFinite μS := h.2.2.2.2.1.1
  have hcm : Measurable (avgS μS ρ) := measurable_avgS hρm
  have hH : Measurable (fun x => F x * (avgS μS ρ x)⁻¹) := hF.mul hcm.inv
  have hHi : ∀ s ∈ S, ∀ x : MtM m, Matrix.of x ∈ G →
      F (mm s x) * (avgS μS ρ (mm s x))⁻¹ = F x * (avgS μS ρ x)⁻¹ := by
    intro s hs x hx
    rw [hFi s hs x hx, avgS_mm h hρm (t := s) hs x]
  have hw := weil_inv h hH hρm hHi
  have hint : ∫⁻ x, avgS μS ρ x ∂ν ≠ ⊤ := by
    have := weil h hρm
    rw [this] at hρi
    exact hρi
  have hfin : ∀ᵐ x ∂ν, avgS μS ρ x < ⊤ := ae_lt_top hcm hint
  rw [hw]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with x hx
  change F x = F x * (avgS μS ρ x)⁻¹ * avgS μS ρ x
  rw [mul_assoc, ENNReal.inv_mul_cancel (avgS_ne_zero h hρm hρ0 x) hx.ne, mul_one]
end Formalism.MainNotions.S.Pv.QuotUniq
