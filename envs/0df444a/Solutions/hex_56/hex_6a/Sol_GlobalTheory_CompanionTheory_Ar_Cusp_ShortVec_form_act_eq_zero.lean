-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.form_act_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:28:56.413217+00:00
-- url     : https://prove2.me/submissions/281f1620-e81f-4067-a6fe-47021763e33f

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
import Theorems.hex_fb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_abs_form_le
import Theorems.hex_18.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_him
import Theorems.hex_ac.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_norm_act_le
import Theorems.hex_7c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ShortVectorsOrthogonal_rpow_neg_half_mul_self_3367405b2c2d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
theorem _root_.solution (R : RiemLat E g Λ) {a : 𝓞 E} {vr : ℝ} (hvr : 0 < vr)
    (ha : ∀ s : E →+* ℂ, ‖s (a : E)‖ ≤ vr) {x y : Λ} (hx : ‖per R x‖ < vr ^ (-(1 / 2 : ℝ)))
    (hy : ‖per R y‖ < vr ^ (-(1 / 2 : ℝ))) : R.form (a • x) y = 0 := by
  set r := vr ^ (-(1 / 2 : ℝ)) with hr
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hvr _
  have hrr : vr * (r * r) = 1 := by
    rw [hr, GroundTheory.Heights₂.Heights.LowerBound.ShortVectorsOrthogonal.rpow_neg_half_mul_self hvr,
      mul_inv_cancel₀ hvr.ne']
  have h1 := abs_form_le (per R) R.form (him R) (a • x) y
  have h2 := norm_act_le R hvr ha x
  have h3 : ‖per R (a • x)‖ * ‖per R y‖ < 1 := by
    have hx0 := norm_nonneg (per R x)
    have hy0 := norm_nonneg (per R y)
    calc ‖per R (a • x)‖ * ‖per R y‖ ≤ (vr * ‖per R x‖) * ‖per R y‖ :=
          mul_le_mul_of_nonneg_right h2 hy0
      _ = vr * (‖per R x‖ * ‖per R y‖) := by ring
      _ < vr * (r * r) := by
          refine mul_lt_mul_of_pos_left ?_ hvr
          calc ‖per R x‖ * ‖per R y‖ ≤ ‖per R x‖ * r := mul_le_mul_of_nonneg_left hy.le hx0
            _ < r * r := mul_lt_mul_of_pos_right hx hr_pos
      _ = 1 := hrr
  have h4 : |((R.form (a • x) y : ℤ) : ℝ)| < 1 := h1.trans_lt h3
  have h5 : |R.form (a • x) y| < 1 := by exact_mod_cast h4
  exact Int.abs_lt_one_iff.mp h5
end GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
