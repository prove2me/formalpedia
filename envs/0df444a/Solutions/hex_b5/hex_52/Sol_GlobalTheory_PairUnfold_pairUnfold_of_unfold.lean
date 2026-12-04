-- Prove2me | solution 1 for GlobalTheory.PairUnfold.pairUnfold_of_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:38:52.96014+00:00
-- url     : https://prove2.me/submissions/6a74d252-1a96-44ec-9ff9-bb4c715a5636

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_44.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfG
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PairUnfoldOfUnfold
import Theorems.hex_89.hex_44.Thm_GlobalTheory_PairUnfold_pairDens_dom
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_PairUnfold_pairDens_meas
import Theorems.hex_49.hex_67.Thm_GlobalTheory_PairUnfold_pairDens_rmul
import Theorems.hex_d9.hex_b3.Thm_GlobalTheory_PairUnfold_pairDens_lact
import Theorems.hex_68.hex_b9.Thm_GlobalTheory_PairUnfold_kaF_meas
import Theorems.hex_27.hex_2d.Thm_GlobalTheory_PairUnfold_enorm_le
import Theorems.hex_0f.hex_f7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_ae_OmF__9487f78edd9d
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_fe.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_B
import Theorems.hex_f1.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_G
import Theorems.hex_ce.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_dom
import Theorems.hex_30.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_meas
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PairUnfold
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PairUnfold
theorem _root_.solution :
    (∀ (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ FF, IsFundSet X x0 FF → ∀ h : Frame X.Ψ r → ℂ, Measurable h → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, h (rmul x b) = h x) → Integrable (fun z => h (cpt X x0 z)) (muF X x0) → ∫ z, h (cpt X x0 z) ∂muF X x0 = ∫ z in FF, ∑' γ : X.Γ, h (lact γ.1 (cpt X x0 z)) ∂muF X x0) → (KaUnfoldStatement (E := E)) → (PairUnfoldStatement (E := E)) := by
  intro hU hKa r X x0 hx0 hPD la W bb hW _ hbb F P _ hIn hP hPF FF hFF f0 hf0 hfF
  have hsec := hf0.1.1
  obtain ⟨C, hCt, hC⟩ := hKa r X x0 hx0 hPD FF hFF bb hbb
  have hφm := OntoE.phiF_meas X hsec.1.continuousOn hW.1
  have hφ := hC (OntoE.phiF X f0 W) hφm (OntoE.phiF_B X hsec.2.1 hW) (OntoE.phiF_G X hsec.2.2 hW)
  have hFFeq : ∫⁻ z in FF, OntoE.phiF X f0 W (cpt X x0 z) ∂muF X x0 =
      ∫⁻ z in FF, ENNReal.ofReal (‖f0 (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ∂muF X x0 :=
    setLIntegral_congr_fun hFF.1 (fun z hz => OntoE.phiF_dom X f0 W (hFF.2.1 hz))
  have hI : ∫⁻ z, ENNReal.ofReal (kaF X x0 bb z) * OntoE.phiF X f0 W (cpt X x0 z) ∂muF X x0 < ⊤ := by
    refine hφ.trans_lt (ENNReal.mul_lt_top hCt ?_)
    rw [hFFeq]; exact hfF
  have hcm : Measurable (cpt X x0) := (FundSetPf.cont_cpt X x0).measurable
  have hae := FundSetPf.ae_OmF' X x0
  have hm := pairDens_meas X hP.1.continuousOn hsec.1.continuousOn hW.1
  have hint : Integrable (fun z => pairDens X P f0 W (cpt X x0 z)) (muF X x0) := by
    refine ⟨(hm.comp hcm).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ z, ‖pairDens X P f0 W (cpt X x0 z)‖ₑ ∂muF X x0
        ≤ ∫⁻ z, (ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) +
            ENNReal.ofReal (kaF X x0 bb z) * OntoE.phiF X f0 W (cpt X x0 z)) ∂muF X x0 := by
          refine lintegral_mono_ae (hae.mono fun z hz => ?_)
          rw [pairDens_dom X P f0 W hz, OntoE.phiF_dom X f0 W hz, hPF z hz]
          exact enorm_le (Real.exp_pos _) _ _ _
      _ < ⊤ := by
          have hB : Measurable fun z => ENNReal.ofReal (kaF X x0 bb z) *
              OntoE.phiF X f0 W (cpt X x0 z) :=
            (ENNReal.measurable_ofReal.comp (kaF_meas X x0 bb)).mul (hφm.comp hcm)
          rw [lintegral_add_right _ hB]
          exact ENNReal.add_lt_top.2 ⟨hIn, hI⟩
  have key := hU r X x0 hx0 FF hFF _ hm (pairDens_rmul X hP.2 hsec.2.1 hW) hint
  calc _ = ∫ z in FF, ∑' γ : X.Γ, pairDens X P f0 W (lact γ.1 (cpt X x0 z)) ∂muF X x0 := by
        refine setIntegral_congr_fun hFF.1 fun z hz => ?_
        have hz' : cpt X x0 z ∈ X.dom := hFF.2.1 hz
        simp only [poin]
        rw [mul_assoc, ← tsum_mul_right]
        exact tsum_congr fun γ => (pairDens_lact X hsec.2.2 hW γ.2 hz').symm
    _ = _ := by
        rw [← key]
        refine integral_congr_ae (hae.mono fun z hz => ?_)
        simp only
        rw [pairDens_dom X P f0 W hz, hPF z hz]
end GlobalTheory.PairUnfold
