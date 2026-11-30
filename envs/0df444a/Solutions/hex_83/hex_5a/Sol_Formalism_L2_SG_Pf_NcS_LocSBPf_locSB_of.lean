-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LocSBPf.locSB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:46.96371+00:00
-- url     : https://prove2.me/submissions/b006ba9a-f8b3-42f5-9c38-668d3c2ae57a

import Mathlib
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Theorems.hex_65.hex_5d.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_gram_smul
import Theorems.hex_61.hex_d0.Thm_Formalism_L2_SG_Pf_NcS_LocSBPf_exists_C
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_45.hex_95.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_ev_crd_oev
import Theorems.hex_1a.hex_8d.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_ev_int
import Theorems.hex_af.hex_77.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_ev_latLoc_std
import Theorems.hex_fa.hex_9b.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_int_smul_mem
import Theorems.hex_b8.hex_df.Thm_Formalism_L2_SG_Pf_NcS_KfOrbPf_mem_oev_of_std
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_4a.Thm_MassDataLevelSSteps_LatTop_exists_common_mult
import Theorems.hex_1e.hex_ae.Thm_MassDataMassesW_KCptW_ratV_zsmul
import Theorems.hex_16.hex_e9.Thm_MassDataMassesW_KCptW_span_std
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_64.hex_80.Thm_PI_VolStabSW_PositiveNearLattice_isClopen_latV
import Theorems.hex_b8.hex_65.Thm_PI_VolStabSW_PositiveNearLattice_isCompact_latV
import Theorems.hex_10.hex_4a.Thm_PI_VolStabSW_VolAAW_ev_int
import Theorems.hex_fc.hex_21.Thm_PI_VolStabS_LocPosW_gramR_ratTup
import Theorems.hex_bf.hex_29.Thm_PI_VolStabS_PositiveNearLattice_isClopen_latV
import Theorems.hex_68.hex_47.Thm_PI_VolStabS_PositiveNearLattice_isCompact_latV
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
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcS.FinVolSk Formalism.L2.SG.Pf.NcS.KfOrbPf
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcS.LocSBPf
theorem _root_.solution (hW : WittLocT) (hI : IntWittAE) : LocSB := by
  intro F E _ _ _ _ _ σ n J a X0 Λ hCM hJ hdet hLat
  classical
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hI' := hI F E σ n J a X0 Λ hCM hJ hdet hLat
  obtain ⟨L, hL, rfl⟩ := hLat
  let b := Module.finBasis F E
  choose C' hC'o hC'c hC'eq using fun v => exists_C σ J X0 v L hL (hW F E σ n J a X0 hCM hJ hdet v)
  let KY : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin a → Fin n → Fv F v ⊗[F] E) := fun v =>
    {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v, X = k • ratTup (F := F) (Fv F v) X0}
  let LT : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin a → Fin n → Fv F v ⊗[F] E) := fun v =>
    {X | gramR (Fv F v) σ J X = (gramE σ J X0).map (inclR (Fv F v))}
  have hsub : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, KY v ⊆ latV b v := by
    obtain ⟨N, hN0, hN⟩ := MassDataLevelSSteps.LatTop.exists_common_mult
      (MassDataMassesW.KCptW.stdSub : Submodule (𝓞 E) (Fin n → E)) MassDataMassesW.KCptW.span_std X0
    filter_upwards [ev_latLoc_std L hL, ev_int ((N : F)⁻¹), ev_crd_oev b] with v hv hNv hc
    rintro _ ⟨k, hk, rfl⟩
    intro c i l
    have hk' : HA.mat (Fv F v) σ J k ∈ Kloc (E := E) v
        ((MassDataMassesW.KCptW.stdSub : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) := by
      intro y; rw [← hv]; exact hk y
    have hYc : ratTup (F := F) (Fv F v) X0 c ∈ latLoc (E := E) v
        ((MassDataMassesW.KCptW.stdSub : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) := by
      apply int_smul_mem v N hN0 hNv
      rw [show N • ratTup (F := F) (Fv F v) X0 c = ratV (F := F) (Fv F v) (N • X0 c) from
        (MassDataMassesW.KCptW.ratV_zsmul v N (X0 c)).symm]
      exact Submodule.subset_span ⟨_, hN c, rfl⟩
    have h2 := (hk' _).1 hYc
    exact hc _ (mem_oev_of_std v _ h2 i) l
  have hgood : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, latV b v ∩ LT v = KY v := by
    filter_upwards [hI' _ b, hsub] with v h1 h2
    ext X
    constructor
    · rintro ⟨hX, hXT⟩
      obtain ⟨k, hk, hkX⟩ := h1 X hX hXT
      exact ⟨k, hk, hkX.symm⟩
    · intro hX
      refine ⟨h2 hX, ?_⟩
      obtain ⟨k, hk, rfl⟩ := hX
      show gramR (Fv F v) σ J (k • ratTup (F := F) (Fv F v) X0) = _
      rw [gram_smul]
      exact PI.VolStabS.LocPosW.gramR_ratTup (Fv F v) σ J X0
  let C : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin a → Fin n → Fv F v ⊗[F] E) := fun v =>
    if latV b v ∩ LT v = KY v then latV b v else C' v
  have hCo : ∀ v, IsClopen (C v) ∧ IsCompact (C v) := by
    intro v
    by_cases h : latV b v ∩ LT v = KY v
    · simp only [C, if_pos h]
      exact ⟨PI.VolStabS.PositiveNearLattice.isClopen_latV b v a n, PI.VolStabS.PositiveNearLattice.isCompact_latV b v a n⟩
    · simp only [C, if_neg h]
      exact ⟨hC'o v, hC'c v⟩
  refine ⟨_, b, C, fun v => ?_, fun v => (hCo v).1.isOpen.measurableSet, fun v => ?_, ?_⟩
  · exact ⟨(LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ)) (hCo v).1).isLocallyConstant,
      HasCompactSupport.intro' (hCo v).2 (hCo v).1.isClosed fun Y hY => Set.indicator_of_notMem hY _⟩
  · by_cases h : latV b v ∩ LT v = KY v
    · simp only [C, if_pos h]
      exact h
    · simp only [C, if_neg h]
      exact hC'eq v
  · filter_upwards [hgood] with v hv
    simp only [C, if_pos hv]
end Formalism.L2.SG.Pf.NcS.LocSBPf
