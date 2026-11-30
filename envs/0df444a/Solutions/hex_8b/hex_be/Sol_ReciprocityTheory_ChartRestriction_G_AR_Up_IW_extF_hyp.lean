-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.extF_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:54.113445+00:00
-- url     : https://prove2.me/submissions/b214ce41-89b0-4bef-bae6-3123d21955af

import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Theorems.hex_f9.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_muF_lintegral
import Theorems.hex_e7.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rhoF_split
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_fc.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_rhF_nonneg
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_38.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_densF_pos
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x0 : Frame X.Ψ r) (ho : IsOrth X x0) (Fp : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ)
    (C0 : ℝ) (hψb : ∀ x ∈ X.dom, ψ x ≤ C0) (bb : ℝ) (hbb : 0 ≤ bb) (F : V (nd X) → ℂ)
    (hint : ∫⁻ z in OmF X x0, ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Fp ψ bb z) < ⊤) :
    ∀ C : Set (Frame X.Ψ r), IsCompact C → C ⊆ X.dom →
      ∫⁻ z in sat X x0 C, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-phla X Fp (cpt X x0 z))) ∂muF X x0 < ⊤ := by
  intro C _ _
  have hmeas : MeasurableSet (OmF X x0) := (ExF.isOpen_OmF X x0).measurableSet
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
  rw [muF_lintegral]
  have hfin : ∫⁻ z in OmF X x0, ENNReal.ofReal (Real.exp C0) *
      ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Fp ψ bb z) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ae_restrict_mem hmeas] with z hz
  have hd := (densF_pos X x0 hz).le
  have hψ := hψb _ hz
  have hrh := ExF.rhF_nonneg X x0 ho hz
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (Real.exp_pos _).le, rhoF_split X x0 Fp ψ bb hz]
  apply ENNReal.ofReal_le_ofReal
  have key : 1 ≤ Real.exp C0 * (Real.exp (-(phla X Fp (cpt X x0 z) + ψ (cpt X x0 z))) /
      kaF X x0 bb z) * Real.exp (phla X Fp (cpt X x0 z)) := by
    unfold kaF
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_nonneg hbb hrh]
  have he : Real.exp (phla X Fp (cpt X x0 z)) * Real.exp (-phla X Fp (cpt X x0 z)) = 1 := by
    rw [← Real.exp_add]; simp
  have hA : 0 ≤ ‖F z‖ ^ 2 := by positivity
  have hE : 0 ≤ Real.exp (-phla X Fp (cpt X x0 z)) := (Real.exp_pos _).le
  calc densF X x0 z * (‖F z‖ ^ 2 * Real.exp (-phla X Fp (cpt X x0 z)))
      = (densF X x0 z * ‖F z‖ ^ 2 * Real.exp (-phla X Fp (cpt X x0 z))) * 1 := by ring
    _ ≤ (densF X x0 z * ‖F z‖ ^ 2 * Real.exp (-phla X Fp (cpt X x0 z))) *
        (Real.exp C0 * (Real.exp (-(phla X Fp (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z) *
          Real.exp (phla X Fp (cpt X x0 z))) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg hd hA) hE)
    _ = Real.exp C0 * (‖F z‖ ^ 2 * (densF X x0 z * (Real.exp (-(phla X Fp (cpt X x0 z) +
          ψ (cpt X x0 z))) / kaF X x0 bb z))) *
          (Real.exp (phla X Fp (cpt X x0 z)) * Real.exp (-phla X Fp (cpt X x0 z))) := by ring
    _ = _ := by rw [he, mul_one]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
