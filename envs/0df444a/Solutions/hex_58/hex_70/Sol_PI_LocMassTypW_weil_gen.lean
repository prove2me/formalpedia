-- Prove2me | solution 1 for PI.LocMassTypW.weil_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:26:32.032143+00:00
-- url     : https://prove2.me/submissions/1f6ea470-5cee-4b5d-9819-1390aac2c842

import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
import Definitions.hex_34.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) {a : ℕ}
    (X0 : Fin a → Fin n → E) (μG : Measure (HA (Fv F v) σ J))
    (μ' : Measure (stabT (Fv F v) σ J X0)) (ν : Measure (TupV (E := E) v n a))
    (hc : IsCompatLoc σ J v X0 μG μ' ν) (C : Set (HA (Fv F v) σ J)) (hCm : MeasurableSet C)
    (D : Set (stabT (Fv F v) σ J X0)) (hDm : MeasurableSet D)
    (hCD : ∀ c ∈ C, ∀ h : stabT (Fv F v) σ J X0, c * (h : HA (Fv F v) σ J) ∈ C ↔ h ∈ D)
    (hAm : MeasurableSet ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) X0) '' C)) :
    ν ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) X0) '' C) * μ' D = μG C := by
  classical
  set X0r := ratTup (F := F) (Fv F v) X0 with hX0r
  set A := (fun c : HA (Fv F v) σ J => c • X0r) '' C with hAdef
  let s : TupV (E := E) v n a → HA (Fv F v) σ J := fun Y =>
    if hY : Y ∈ A then hY.choose else if h' : ∃ g : HA (Fv F v) σ J, g • X0r = Y then h'.choose else 1
  have hs : ∀ Y, (∃ g : HA (Fv F v) σ J, g • X0r = Y) → s Y • X0r = Y := by
    intro Y hY
    by_cases hA : Y ∈ A
    · simp only [s, dif_pos hA]; exact hA.choose_spec.2
    · simp only [s, dif_neg hA, dif_pos hY]; exact hY.choose_spec
  have hf : Measurable (C.indicator (1 : HA (Fv F v) σ J → ENNReal)) := measurable_one.indicator hCm
  have key := hc.2 _ hf s hs
  have hL : ∫⁻ g, C.indicator (1 : HA (Fv F v) σ J → ENNReal) g ∂μG = μG C := lintegral_indicator_one hCm
  have hpt : ∀ Y, (∃ g : HA (Fv F v) σ J, g • X0r = Y) →
      ∫⁻ h', C.indicator (1 : HA (Fv F v) σ J → ENNReal) (s Y * (h' : HA (Fv F v) σ J)) ∂μ' =
        A.indicator (fun _ => μ' D) Y := by
    intro Y hY
    by_cases hA : Y ∈ A
    · rw [Set.indicator_of_mem hA]
      have hk : hA.choose ∈ C := hA.choose_spec.1
      have hsY : s Y = hA.choose := by simp only [s, dif_pos hA]
      rw [← lintegral_indicator_one hDm]
      congr 1
      funext h'
      rw [hsY]
      by_cases hh : h' ∈ D
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem ((hCD _ hk h').2 hh)]; rfl
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (fun hm => hh ((hCD _ hk h').1 hm))]
    · rw [Set.indicator_of_notMem hA]
      have hz : ∀ h' : stabT (Fv F v) σ J X0,
          C.indicator (1 : HA (Fv F v) σ J → ENNReal) (s Y * (h' : HA (Fv F v) σ J)) = 0 := by
        intro h'
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hA
        refine ⟨s Y * (h' : HA (Fv F v) σ J), hmem, ?_⟩
        have hst : (h' : HA (Fv F v) σ J) • X0r = X0r := h'.2
        show (s Y * (h' : HA (Fv F v) σ J)) • X0r = Y
        rw [mul_smul, hst, hs Y hY]
      simp [hz]
  have hae : ∀ᵐ Y ∂ν, ∃ g : HA (Fv F v) σ J, g • X0r = Y := ae_iff.mpr hc.1
  have hR' : ∫⁻ Y, ∫⁻ h', C.indicator (1 : HA (Fv F v) σ J → ENNReal) (s Y * (h' : HA (Fv F v) σ J)) ∂μ' ∂ν =
      ∫⁻ Y, A.indicator (fun _ => μ' D) Y ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hae] with Y hY
    exact hpt Y hY
  rw [hL, hR', lintegral_indicator_const hAm] at key
  rw [key, mul_comm]
end PI.LocMassTypW
