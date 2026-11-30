-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.int_str_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:52:20.953264+00:00
-- url     : https://prove2.me/submissions/8e023009-d297-4de5-b7cd-f875a77350f7

import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Theorems.hex_f1.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_integrable_of_cont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_ae.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_integrable_of_cont
import Theorems.hex_2d.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_isURepOn
import Theorems.hex_40.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_eq_trace_restrict_of_range_le
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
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
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
  {Kg : Type*} [TopologicalSpace Kg] [CompactSpace Kg] [MeasurableSpace Kg] [BorelSpace Kg]
  {μ : Measure Kg} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {Y Y₀ : Submodule ℂ (TensorProduct ℂ D (Fock n))} [FiniteDimensional ℂ Y] (hle : Y₀ ≤ Y)
    (hSK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ Y, wK hD hk y ∈ Y)
    (hY0K : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ Y₀, wK hD hk y ∈ Y₀)
    (hYG : ∀ y ∈ Y, gradT y ∈ Y) (hY0G : ∀ y ∈ Y₀, gradT y ∈ Y₀)
    {φ : Kg → Matrix (Fin n) (Fin n) ℂ} (hφc : Continuous φ) (hφK : ∀ g, φ g ∈ Kset ε)
    {c : Kg → ℂ} (hc : Continuous c)
    (hrange : ∀ y : TSub Y, tsubVal Y ((∫ k, c k • tOp hD hSK (φ k) ∂μ) y) ∈ Y₀) :
    ∫ k, c k * LinearMap.trace ℂ Y ((gradT ∘ₗ wK hD (hφK k)).restrict
        (fun y hy => hYG _ (hSK _ (hφK k) y hy))) ∂μ =
      ∫ k, c k * LinearMap.trace ℂ Y₀ ((gradT ∘ₗ wK hD (hφK k)).restrict
        (fun y hy => hY0G _ (hY0K _ (hφK k) y hy))) ∂μ := by
  classical
  set Yt := TSub Y
  let W : Kg → (Yt →L[ℂ] Yt) := fun k => tOp hD hSK (φ k)
  have hWc : Continuous W := by
    rw [continuous_clm_apply]
    intro y
    exact ((tOp_isURepOn hD hSK hσ).2.2 y).comp_continuous hφc hφK
  let Γt : Yt →L[ℂ] Yt := LinearMap.toContinuousLinearMap
    ((gradT.restrict hYG : Y →ₗ[ℂ] Y) : Yt →ₗ[ℂ] Yt)
  let Y0t : Submodule ℂ Yt := Y₀.comap (tsubVal Y)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Y0t
  let π : Yt →ₗ[ℂ] Yt := Y0t.subtype ∘ₗ Y0t.linearProjOfIsCompl C hC
  have hπ : ∀ z ∈ Y0t, π z = z := fun z hz => by
    show ((Y0t.linearProjOfIsCompl C hC z : Y0t) : Yt) = z
    have := Submodule.linearProjOfIsCompl_apply_left hC ⟨z, hz⟩
    exact congrArg Subtype.val this
  have hπr : ∀ z, π z ∈ Y0t := fun z => (Y0t.linearProjOfIsCompl C hC z).2
  let ℓl : (Yt →L[ℂ] Yt) →ₗ[ℂ] ℂ :=
    { toFun := fun A => LinearMap.trace ℂ Yt ((LinearMap.id - π) ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (A : Yt →ₗ[ℂ] Yt))
      map_add' := fun A A' => by simp [LinearMap.comp_add]
      map_smul' := fun a A => by simp [LinearMap.comp_smul] }
  let ℓ := LinearMap.toContinuousLinearMap ℓl
  have hint : Integrable (fun k => c k • W k) μ := integrable_of_cont (hc.smul hWc)
  set Bt := ∫ k, c k • W k ∂μ
  have hB0 : ℓ Bt = 0 := by
    show LinearMap.trace ℂ Yt ((LinearMap.id - π) ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (Bt : Yt →ₗ[ℂ] Yt)) = 0
    have : (LinearMap.id - π) ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (Bt : Yt →ₗ[ℂ] Yt) = 0 := by
      apply LinearMap.ext
      intro y
      have hy : Γt (Bt y) ∈ Y0t := hY0G _ (hrange y)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply]
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hπ _ hy, sub_self]
    rw [this, map_zero]
  have hcomm : ℓ Bt = ∫ k, c k * ℓ (W k) ∂μ := by
    rw [← ContinuousLinearMap.integral_comp_comm ℓ hint]
    simp only [map_smul, smul_eq_mul]

  have hWk : ∀ k, ((W k : Yt →L[ℂ] Yt) : Yt →ₗ[ℂ] Yt) =
      (((wK hD (hφK k)).restrict (hSK _ (hφK k)) : Y →ₗ[ℂ] Y) : Yt →ₗ[ℂ] Yt) := by
    intro k
    simp only [W, tOp, dif_pos (hφK k)]
    rfl
  have hY : ∀ k, LinearMap.trace ℂ Y ((gradT ∘ₗ wK hD (hφK k)).restrict
      (fun y hy => hYG _ (hSK _ (hφK k) y hy))) =
      LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) := by
    intro k
    rw [hWk]
    rfl
  have hY0 : ∀ k, LinearMap.trace ℂ Y₀ ((gradT ∘ₗ wK hD (hφK k)).restrict
      (fun y hy => hY0G _ (hY0K _ (hφK k) y hy))) =
      LinearMap.trace ℂ Yt (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) := by
    intro k
    have hr : LinearMap.range (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) ≤ Y0t := by
      rintro _ ⟨y, rfl⟩
      exact hπr _
    rw [trace_eq_trace_restrict_of_range_le _ _ hr]
    have hmem : ∀ z : Y0t, tsubVal Y (z : Yt) ∈ Y₀ := fun z => z.2
    let f : Y0t →ₗ[ℂ] Y₀ :=
      { toFun := fun z => ⟨tsubVal Y (z : Yt), hmem z⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        have h' : ((f x : Y₀) : TensorProduct ℂ D (Fock n)) = ((f y : Y₀) : TensorProduct ℂ D (Fock n)) := by
          rw [hxy]
        exact Subtype.ext (tsubVal_injective h')
      · intro y
        exact ⟨⟨(show Yt from ⟨y, hle y.2⟩), y.2⟩, rfl⟩
    let e := LinearEquiv.ofBijective f hf
    rw [← LinearMap.trace_conj' _ e]
    congr 1
    apply LinearMap.ext
    intro y
    rw [LinearEquiv.conj_apply_apply]
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    have hx : (Γt : Yt →ₗ[ℂ] Yt) ((W k : Yt →ₗ[ℂ] Yt) (x : Yt)) ∈ Y0t := by
      rw [hWk]
      exact hY0G _ (hY0K _ (hφK k) _ x.2)
    show _ = tsubVal Y (π ((Γt : Yt →ₗ[ℂ] Yt) ((W k : Yt →ₗ[ℂ] Yt) (x : Yt))))
    rw [hπ _ hx, hWk]
    rfl
  have hℓ : ∀ k, ℓ (W k) = LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) -
      LinearMap.trace ℂ Yt (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) := by
    intro k
    show LinearMap.trace ℂ Yt ((LinearMap.id - π) ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) = _
    rw [LinearMap.sub_comp, map_sub, LinearMap.id_comp]
  have htc : Continuous fun k => LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) := by
    let m : (Yt →L[ℂ] Yt) →ₗ[ℂ] ℂ :=
      { toFun := fun A => LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (A : Yt →ₗ[ℂ] Yt))
        map_add' := fun A A' => by simp [LinearMap.comp_add]
        map_smul' := fun a A => by simp [LinearMap.comp_smul] }
    exact (LinearMap.continuous_of_finiteDimensional m).comp hWc
  have hℓc : Continuous fun k => ℓ (W k) := ℓ.continuous.comp hWc
  have hdiff : ∫ k, c k * (LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) -
      LinearMap.trace ℂ Yt (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt))) ∂μ = 0 := by
    rw [← hB0, hcomm]
    simp only [hℓ]
  simp only [hY, hY0]
  have hi1 : Integrable (fun k => c k * LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt))) μ :=
    integrable_of_cont (hc.mul htc)
  have hi2 : Integrable (fun k => c k *
      LinearMap.trace ℂ Yt (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt))) μ := by
    refine integrable_of_cont (hc.mul ?_)
    have : (fun k => LinearMap.trace ℂ Yt (π ∘ₗ (Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt))) =
        fun k => LinearMap.trace ℂ Yt ((Γt : Yt →ₗ[ℂ] Yt) ∘ₗ (W k : Yt →ₗ[ℂ] Yt)) - ℓ (W k) := by
      funext k
      rw [hℓ]
      ring
    rw [this]
    exact htc.sub hℓc
  rw [← sub_eq_zero, ← integral_sub hi1 hi2]
  simpa only [mul_sub] using hdiff
end ReciprocityTheory.ChartRestriction.DS.TRGap
