-- Prove2me | solution 1 for GlobalTheory.CurvInterp.modelWeight_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:27.36122+00:00
-- url     : https://prove2.me/submissions/068a4528-c735-4e6f-b6a8-11652619e601

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_4d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNorm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
namespace GlobalTheory.CurvInterp
theorem _root_.solution {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ‖ζ‖ < 1) :
    0 < ‖ζ‖ ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ ^ 2 ∧ ‖ζ‖ ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ ^ 2 ≤ 1 := by
  have hr : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have hlog : Real.log ‖ζ‖ < 0 := Real.log_neg hr h1
  have hpi : 0 < 2 * Real.pi := by positivity
  have ht : 0 < GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf; exact div_pos (by linarith) hpi
  refine ⟨by positivity, ?_⟩

  have hl : -Real.log ‖ζ‖ ≤ 1 / ‖ζ‖ - 1 := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hr)
    rw [one_div, Real.log_inv] at this; rwa [one_div]
  have hrt : ‖ζ‖ * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ ≤ 1 := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf
    rw [mul_div_assoc', div_le_one hpi]
    have : ‖ζ‖ * -Real.log ‖ζ‖ ≤ ‖ζ‖ * (1 / ‖ζ‖ - 1) := mul_le_mul_of_nonneg_left hl hr.le
    rw [mul_sub, mul_one_div_cancel hr.ne', mul_one] at this
    nlinarith [Real.pi_gt_three]
  have hpos : 0 ≤ ‖ζ‖ * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ := by positivity
  calc ‖ζ‖ ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ ^ 2 = (‖ζ‖ * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tOf ζ) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ hpos hrt
end GlobalTheory.CurvInterp
