-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.pairUnfold_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:40.029739+00:00
-- url     : https://prove2.me/submissions/93748ee7-9310-47ff-8b7b-ed3bf6182056

import Definitions.hex_24.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfB
import Definitions.hex_53.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPf
import Theorems.hex_df.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_conj_chi
import Theorems.hex_a8.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_Gu_dom
import Theorems.hex_20.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_unfoldedDensity_on_dom
import Theorems.hex_46.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_Gu_meas
import Theorems.hex_5d.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_measurable_unfoldedDensity
import Theorems.hex_f8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_Gu_rmul
import Theorems.hex_1d.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_unfoldedDensity_borel_invariant
import Theorems.hex_33.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_unfoldedDensity_gamma_invariant
import Theorems.hex_00.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_ineq_pt
import Theorems.hex_47.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_enorm_ind_mul
import Theorems.hex_fc.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_ka_meas
import Theorems.hex_91.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_ae_OmF
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_69.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_T_meas
import Theorems.hex_3c.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_ae_unique
import Theorems.hex_ea.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_cont
import Theorems.hex_4b.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cunfold_one
import Theorems.hex_98.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_cont
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_cd.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lunfold
import Theorems.hex_bb.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lunfold_one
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf
theorem _root_.solution (hM : MeasInvStatement (E := E)) (hK : KaUnfoldStatement (E := E))
    (hLU : LUStatement (E := E)) : PairUnfoldStatement (E := E) := by
  intro r X x0 hx0 hPD la W bb hW hWl hbb F P hF hInAt hP hPF FF hFF f0 hf0 hf0FF
  obtain ⟨D⟩ := ExtFPf.luData_of hLU X x0 hx0
  have hf0S : X.IsSec la f0 := hf0.1.1
  have hGm : Measurable (Gu X P f0 W) := Gu_meas X hP.1.continuousOn hf0S.1.continuousOn hW.1
  have hGB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Gu X P f0 W (rmul x b) = Gu X P f0 W x :=
    fun x hx b hb => Gu_rmul X hP.2 hf0S.2.1 hW.2.1 hx hb
  have hnB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ‖Gu X P f0 W (rmul x b)‖ₑ = ‖Gu X P f0 W x‖ₑ :=
    fun x hx b hb => by rw [hGB x hx b hb]
  have hG_lact : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, Gu X P f0 W (lact γ x) =
      (X.χ la γ)⁻¹ * P (lact γ x) * (starRingEnd ℂ) (f0 x) * ((W x).toReal : ℂ) := by
    intro γ hγ x hx
    rw [Gu_dom X ((lact_mem_dom_iff X hγ x).mpr hx), hf0S.2.2 γ hγ x hx, hW.2.2 γ hγ x hx, map_mul,
      conj_chi X hγ]
    ring

  have hfin : ∫⁻ z, ‖Gu X P f0 W (cpt X x0 z)‖ₑ ∂muF X x0 < ⊤ := by
    obtain ⟨C, hC, hCle⟩ := hK r X x0 hx0 hPD FF hFF bb hbb
    have hI2 : ∫⁻ z, ENNReal.ofReal (kaF X x0 bb z) * phi0 X f0 W (cpt X x0 z) ∂muF X x0 < ⊤ := by
      refine lt_of_le_of_lt (hCle _ (measurable_unfoldedDensity X hf0S.1.continuousOn hW.1)
        (fun x hx b hb => unfoldedDensity_borel_invariant X hf0S.2.1 hW.2.1 hx hb)
        (fun γ hγ x hx => unfoldedDensity_gamma_invariant X hf0S.2.2 hW.2.2 hγ hx)) (ENNReal.mul_lt_top hC ?_)
      have : ∫⁻ z in FF, phi0 X f0 W (cpt X x0 z) ∂muF X x0 =
          ∫⁻ z in FF, ENNReal.ofReal (‖f0 (cpt X x0 z)‖ ^ 2) * W (cpt X x0 z) ∂muF X x0 :=
        setLIntegral_congr_fun hFF.1 fun z hz => unfoldedDensity_on_dom X (hFF.2.1 hz)
      rw [this]; exact hf0FF
    calc ∫⁻ z, ‖Gu X P f0 W (cpt X x0 z)‖ₑ ∂muF X x0
        ≤ ∫⁻ z, (ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) +
            ENNReal.ofReal (kaF X x0 bb z) * phi0 X f0 W (cpt X x0 z)) ∂muF X x0 := by
          refine lintegral_mono_ae ?_
          filter_upwards [ExtFPf.ae_OmF] with z hz
          rw [Gu_dom X hz, unfoldedDensity_on_dom X hz, hPF z hz]
          exact ineq_pt _ _ _ (Real.exp_pos _)
      _ = ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2 / kaF X x0 bb z) * W (cpt X x0 z) ∂muF X x0 +
            ∫⁻ z, ENNReal.ofReal (kaF X x0 bb z) * phi0 X f0 W (cpt X x0 z) ∂muF X x0 :=
          lintegral_add_right _ ((ENNReal.measurable_ofReal.comp (ka_meas X x0 bb)).mul
            ((measurable_unfoldedDensity X hf0S.1.continuousOn hW.1).comp (cpt_cont X x0).measurable))
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hInAt, hI2⟩
  have hsum1 : ∑' γ : X.Γ, ∫⁻ z in FF, ‖Gu X P f0 W (lact γ.1 (cpt X x0 z))‖ₑ ∂muF X x0 < ⊤ := by
    rw [lunfold D FF hM hx0 hFF (fun x => ‖Gu X P f0 W x‖ₑ) hGm.enorm hnB]; exact hfin

  have hL : Set.EqOn (fun z => poin X la P (cpt X x0 z) * (starRingEnd ℂ) (f0 (cpt X x0 z)) *
      ((W (cpt X x0 z)).toReal : ℂ)) (fun z => ∑' γ : X.Γ, Gu X P f0 W (lact γ.1 (cpt X x0 z))) FF := by
    intro z hz
    have hzd : cpt X x0 z ∈ X.dom := hFF.2.1 hz
    simp only [poin]
    rw [← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr fun γ => (hG_lact γ.1 γ.2 _ hzd).symm
  rw [setIntegral_congr_fun hFF.1 hL]
  have hmeas1 : ∀ γ : X.Γ, AEStronglyMeasurable (fun z => Gu X P f0 W (lact γ.1 (cpt X x0 z)))
      ((muF X x0).restrict FF) := fun γ =>
    (hGm.comp ((lact_cont X γ.1).comp (cpt_cont X x0)).measurable).aestronglyMeasurable
  rw [integral_tsum hmeas1 hsum1.ne]
  have hcu : ∀ γ : X.Γ, ∫ z in FF, Gu X P f0 W (lact γ.1 (cpt X x0 z)) ∂muF X x0 =
      ∫ z, (T D FF).indicator (1 : Frame X.Ψ r → ℂ) (lact γ.1⁻¹ (cpt X x0 z)) * Gu X P f0 W (cpt X x0 z)
        ∂muF X x0 := fun γ => cunfold_one D FF hM hx0 hFF _ hGm hGB γ.2
  rw [tsum_congr hcu]
  have hmeas2 : ∀ γ : X.Γ, AEStronglyMeasurable (fun z => (T D FF).indicator (1 : Frame X.Ψ r → ℂ)
      (lact γ.1⁻¹ (cpt X x0 z)) * Gu X P f0 W (cpt X x0 z)) (muF X x0) := by
    intro γ
    have h1 : Measurable ((T D FF).indicator (1 : Frame X.Ψ r → ℂ)) :=
      measurable_one.indicator (T_meas D FF hFF.1)
    have h2 : Measurable fun z => lact γ.1⁻¹ (cpt X x0 z) :=
      ((lact_cont X γ.1⁻¹).comp (cpt_cont X x0)).measurable
    exact ((h1.comp h2).mul (hGm.comp (cpt_cont X x0).measurable)).aestronglyMeasurable
  have hsum2 : ∑' γ : X.Γ, ∫⁻ z, ‖(T D FF).indicator (1 : Frame X.Ψ r → ℂ) (lact γ.1⁻¹ (cpt X x0 z)) *
      Gu X P f0 W (cpt X x0 z)‖ₑ ∂muF X x0 ≠ ⊤ := by
    have : ∀ γ : X.Γ, ∫⁻ z, ‖(T D FF).indicator (1 : Frame X.Ψ r → ℂ) (lact γ.1⁻¹ (cpt X x0 z)) *
        Gu X P f0 W (cpt X x0 z)‖ₑ ∂muF X x0 =
        ∫⁻ z in FF, ‖Gu X P f0 W (lact γ.1 (cpt X x0 z))‖ₑ ∂muF X x0 := fun γ => by
      rw [lunfold_one D FF hM hx0 hFF (fun x => ‖Gu X P f0 W x‖ₑ) hGm.enorm hnB γ.2]
      simp only [enorm_ind_mul]
    rw [tsum_congr this]; exact hsum1.ne
  rw [← integral_tsum hmeas2 hsum2]
  refine integral_congr_ae ?_
  filter_upwards [ae_unique D FF hFF] with z ⟨hzO, γ0, hγ0, hu⟩
  rw [tsum_eq_single ⟨γ0, hγ0⟩]
  · rw [Set.indicator_of_mem ((hu γ0 hγ0).mpr rfl), Pi.one_apply, one_mul, Gu_dom X hzO, hPF z hzO]
  · intro γ hne
    rw [Set.indicator_of_notMem, zero_mul]
    intro h
    exact hne (Subtype.ext ((hu γ.1 γ.2).mp h))
end ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf
