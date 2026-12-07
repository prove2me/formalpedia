-- Prove2me | solution 1 for PositivityTheory.Sph.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:45:39.372179+00:00
-- url     : https://prove2.me/submissions/5ca16379-7b1c-4d6c-962d-c4c197dad00a

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_83.hex_20.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlMain
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_e7.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAsm
import Theorems.hex_54.hex_ba.Thm_PositivityTheory_Sph_relIndex_ne_zero_of_nhds
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5d.hex_4b.Thm_GlobalTheory_CompanionTheory_VacLoc_BigCellLocal_Iso_mul
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_GaugeEx_HermMod_Scales_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_af.hex_bc.Thm_PositivityTheory_ThKH_Iwas_InD_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
namespace PositivityTheory.Sph
theorem _root_.solution (hAvg : AvgSt) (L : IsLocRep M ψ om v ω ρ) (hKc : IsCompact (KAt σ W v))
    (hfix : ∀ k ∈ KAt σ W v, ω (1, k) (M.vac v) = M.vac v) (hs : M.vac v ∈ SB _)
    (l₀ : Fn F n d v →ₗ[ℂ] ℂ) (h0 : l₀ (M.vac v) ≠ 0)
    (hX : ∀ g ∈ UAt σ X (evFin F v), ∀ φ ∈ SB _, l₀ (ω (g, 1) φ) = l₀ φ)
    (hfin : ∀ h ∈ UAt σ W (evFin F v), (conjInf (KSub σ W v) h).relIndex (KSub σ W v) ≠ 0) :
    ∃ l, IsSphForm M om v ω l ∧ ∀ h ∈ UAt σ W (evFin F v),
      l (ω (1, h) (M.vac v)) = avgK (KSub σ W v) (fun g => l₀ (ω (1, g) (M.vac v)) / l₀ (M.vac v)) h := by
  classical
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) (AE F E)
  haveI : IsTopologicalGroup (UA σ W.J) := inferInstance
  have o1 := one_mem_UAt (σ := σ) X v
  have oW := one_mem_UAt (σ := σ) W v
  have stabFin : ∀ φ (hφ : φ ∈ SB _), (stabK L φ hφ).relIndex (KSub σ W v) ≠ 0 := fun φ hφ => by
    obtain ⟨U, hU, hU'⟩ := L.smooth φ hφ
    exact relIndex_ne_zero_of_nhds hKc hU fun k hk hkU => ⟨hk, hU' k hkU hk.1⟩
  obtain ⟨lam, hinv, hfor⟩ := hAvg (UA σ W.J) (Fn F n d v) (KSub σ W v) (SB _) (fun g => ω (1, g)) l₀
    (fun k hk φ hφ => L.pres 1 o1 k hk.1 φ hφ) (fun φ hφ => L.one φ hφ) (fun k hk k' hk' φ hφ => L.mulW hk.1 hk'.1 hφ)
    (fun φ hφ => ⟨stabK L φ hφ, fun k hk => hk.1, stabFin φ hφ, fun k hk => hk.2⟩)
  have haug : ∀ g ∈ UAt σ X (evFin F v), ∀ φ ∈ SB _, lam (ω (g, 1) φ) = lam φ := fun g hg φ hφ => by
    have hφ' := L.pres g hg 1 oW φ hφ
    have hHK : stabK L φ hφ ⊓ stabK L _ hφ' ≤ KSub σ W v := fun k hk => hk.1.1
    have hHf := Subgroup.relIndex_inf_ne_zero (stabFin φ hφ) (stabFin _ hφ')
    rw [hfor _ hφ' _ hHK hHf (fun k hk => hk.2.2), hfor _ hφ _ hHK hHf (fun k hk => hk.1.2)]
    congr 1
    refine finsum_congr fun q => ?_
    have hk : ((Quotient.out q : KSub σ W v) : UA σ W.J) ∈ UAt σ W (evFin F v) := (Quotient.out q).2.1
    have e : ω (1, ((Quotient.out q : KSub σ W v) : UA σ W.J)) (ω (g, 1) φ) =
        ω (g, 1) (ω (1, ((Quotient.out q : KSub σ W v) : UA σ W.J)) φ) := by
      rw [← L.mul 1 o1 _ hk g hg 1 oW φ hφ, ← L.mul g hg 1 oW 1 o1 _ hk φ hφ, one_mul, mul_one, mul_one, one_mul]
    change l₀ (ω (1, _) (ω (g, 1) φ)) = l₀ (ω (1, _) φ)
    rw [e, hX g hg _ (L.pres 1 o1 _ hk φ hφ)]
  have hsub : Subsingleton (KSub σ W v ⧸ (KSub σ W v).subgroupOf (KSub σ W v)) :=
    ⟨fun x y => Quotient.inductionOn₂' x y fun a b => QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (a⁻¹ * b).2)⟩
  have hvac : lam (M.vac v) = l₀ (M.vac v) := by
    let q₀ : KSub σ W v ⧸ (KSub σ W v).subgroupOf (KSub σ W v) := QuotientGroup.mk 1
    rw [hfor _ hs (KSub σ W v) le_rfl (by rw [Subgroup.relIndex_self]; exact one_ne_zero) hfix, Subgroup.relIndex_self,
      Nat.cast_one, inv_one, one_mul, finsum_eq_single _ q₀ fun x hx => absurd (Subsingleton.elim x q₀) hx]
    exact congrArg l₀ (hfix _ (Quotient.out q₀).2)
  refine ⟨(l₀ (M.vac v))⁻¹ • lam, ⟨Submodule.span_le.2 ?_, fun k hk φ hφ => ?_, ?_⟩, fun h hh => ?_⟩
  · rintro _ ⟨g, hg, φ, hφ, φ₁, -, ha, rfl⟩
    rw [(L.acts g hg 1 oW φ hφ φ₁).1 ha]
    change (l₀ (M.vac v))⁻¹ • lam (ω (g, 1) φ - φ) = 0
    rw [map_sub, haug g hg φ hφ, sub_self, smul_zero]
  · change (l₀ (M.vac v))⁻¹ • lam (ω (1, k) φ) = (l₀ (M.vac v))⁻¹ • lam φ
    rw [hinv k hk φ hφ]
  · change (l₀ (M.vac v))⁻¹ • lam (M.vac v) = 1
    rw [hvac, smul_eq_mul, inv_mul_cancel₀ h0]
  · have hfixh : ∀ k ∈ conjInf (KSub σ W v) h, ω (1, k) (ω (1, h) (M.vac v)) = ω (1, h) (M.vac v) := fun k hk => by
      obtain ⟨k₁, hk₁, e⟩ := Subgroup.mem_map.1 hk.2
      have e' : k = h * k₁ * h⁻¹ := by rw [← e]; rfl
      rw [← L.mulW hk.1.1 hh hs, e', show h * k₁ * h⁻¹ * h = h * k₁ by group, L.mulW hh hk₁.1 hs, hfix k₁ hk₁]
    change (l₀ (M.vac v))⁻¹ • lam (ω (1, h) (M.vac v)) = _
    rw [hfor _ (L.pres 1 o1 h hh _ hs) _ inf_le_left (hfin h hh) hfixh, avgK, smul_eq_mul, mul_left_comm, mul_finsum]
    congr 1
    refine finsum_congr fun q => ?_
    have hk : ((Quotient.out q : KSub σ W v) : UA σ W.J) ∈ UAt σ W (evFin F v) := (Quotient.out q).2.1
    change (l₀ (M.vac v))⁻¹ * l₀ (ω (1, _) (ω (1, h) (M.vac v))) = _
    rw [← L.mulW hk hh hs, div_eq_inv_mul]
    rfl
end PositivityTheory.Sph
