-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LowestDataIso.exists_iso_of_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:50:10.759162+00:00
-- url     : https://prove2.me/submissions/46670ffa-646f-488c-a6ed-fac7218714e6

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_7b.hex_87.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
import Theorems.hex_1d.hex_b6.Thm_GlobalTheory_CompanionTheory_LowestDataIso_fstL_pair
import Theorems.hex_e0.hex_54.Thm_GlobalTheory_CompanionTheory_LowestDataIso_sndL_pair
import Theorems.hex_aa.hex_af.Thm_GlobalTheory_CompanionTheory_LowestDataIso_ext2
import Theorems.hex_3f.hex_f1.Thm_GlobalTheory_CompanionTheory_LowestDataIso_fstL_sumE
import Theorems.hex_07.hex_0c.Thm_GlobalTheory_CompanionTheory_LowestDataIso_sndL_sumE
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_CompanionTheory_LowestDataIso_glRel_sumE
import Theorems.hex_c2.hex_c7.Thm_GlobalTheory_CompanionTheory_LowestDataIso_kUnit_sumE
import Theorems.hex_fa.hex_2e.Thm_GlobalTheory_CompanionTheory_LowestDataIso_locFin_sumE
import Theorems.hex_45.hex_82.Thm_GlobalTheory_CompanionTheory_LowestDataIso_kHighest_pair
import Theorems.hex_0e.hex_81.Thm_GlobalTheory_CompanionTheory_LowestDataIso_isMin_sumE
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


attribute [local simp] GlobalTheory.CompanionTheory.LowestDataIso.fstL_pair
attribute [local simp] GlobalTheory.CompanionTheory.LowestDataIso.sndL_pair
attribute [local simp] GlobalTheory.CompanionTheory.LowestDataIso.fstL_sumE
attribute [local simp] GlobalTheory.CompanionTheory.LowestDataIso.sndL_sumE

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LowestDataIso
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (lowK)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (LocFin IsMin Cyc mem_cyc cyc_stab hMultAlg)
variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
variable {E : Fin n → Fin n → Module.End ℂ V} {E' : Fin n → Fin n → Module.End ℂ V'}
namespace GlobalTheory.CompanionTheory.LowestDataIso
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam) (hE : GlRel E)
    (hE' : GlRel E') (hU : KUnit ε E) (hU' : KUnit ε E') (hF : LocFin ε E) (hF' : LocFin ε E')
    (hM : IsMin ε E lam) (hM' : IsMin ε E' lam)
    (hS : ∀ S : Submodule ℂ V, (∀ a b, ∀ x ∈ S, E a b x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hS' : ∀ S : Submodule ℂ V', (∀ a b, ∀ x ∈ S, E' a b x ∈ S) → S = ⊥ ∨ S = ⊤)
    {v₁ : V} {v₂ : V'} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (k₁ : KHighest ε E (lowK ε lam) v₁)
    (k₂ : KHighest ε E' (lowK ε lam) v₂) :
    ∃ e : V ≃ₗ[ℂ] V', ∀ a b x, e (E a b x) = E' a b (e x) := by
  set v : WithLp 2 (V × V') := pair v₁ v₂ with hv
  have hv0 : v ≠ 0 := fun h => h₁ (show fstL V V' v = 0 by rw [h, map_zero])
  have hvk : KHighest ε (sumE E E') (lowK ε lam) v := kHighest_pair k₁ k₂
  have hone : ∀ w ∈ Cyc (sumE E E') v, KHighest ε (sumE E E') (lowK ε lam) w → ∃ c : ℂ, w = c • v :=
    fun w hw hh => hMultAlg n ε lam _ (sumE E E') hlam (glRel_sumE hE hE') (kUnit_sumE hU hU')
      (locFin_sumE hF hF') (isMin_sumE hM hM') v w hv0 hvk hh hw
  set C := Cyc (sumE E E') v with hC
  have hvC : v ∈ C := mem_cyc.2 ⟨1, by simp⟩
  have hst : ∀ a b, ∀ w ∈ C, sumE E E' a b w ∈ C := fun a b w hw => cyc_stab a b hw

  have hp₁ : C.map (fstL V V') = ⊤ := by
    refine (hS _ ?_).resolve_left fun h => h₁ ?_
    · rintro a b _ ⟨w, hw, rfl⟩
      exact ⟨_, hst a b w hw, rfl⟩
    · have : v₁ ∈ C.map (fstL V V') := ⟨v, hvC, rfl⟩
      rwa [h, Submodule.mem_bot] at this
  have hp₂ : C.map (sndL V V') = ⊤ := by
    refine (hS' _ ?_).resolve_left fun h => h₂ ?_
    · rintro a b _ ⟨w, hw, rfl⟩
      exact ⟨_, hst a b w hw, rfl⟩
    · have : v₂ ∈ C.map (sndL V V') := ⟨v, hvC, rfl⟩
      rwa [h, Submodule.mem_bot] at this

  have hno₁ : pair v₁ (0 : V') ∉ C := by
    intro h
    obtain ⟨c, hc⟩ := hone _ h (kHighest_pair k₁ ⟨fun a => by simp, fun a b _ _ => by simp⟩)
    have e₁ : v₁ = c • v₁ := by simpa [hv] using congrArg (fstL V V') hc
    have e₂ : (0 : V') = c • v₂ := by simpa [hv] using congrArg (sndL V V') hc
    rcases smul_eq_zero.1 e₂.symm with rfl | h
    · exact h₁ (by simpa using e₁)
    · exact h₂ h
  have hno₂ : pair (0 : V) v₂ ∉ C := by
    intro h
    obtain ⟨c, hc⟩ := hone _ h (kHighest_pair ⟨fun a => by simp, fun a b _ _ => by simp⟩ k₂)
    have e₁ : (0 : V) = c • v₁ := by simpa [hv] using congrArg (fstL V V') hc
    have e₂ : v₂ = c • v₂ := by simpa [hv] using congrArg (sndL V V') hc
    rcases smul_eq_zero.1 e₁.symm with rfl | h
    · exact h₂ (by simpa using e₂)
    · exact h₁ h
  have hsplit : pair v₁ (0 : V') + pair (0 : V) v₂ = v := ext2 (by simp [hv]) (by simp [hv])

  let K₁ : Submodule ℂ V :=
    C.comap ((WithLp.linearEquiv 2 ℂ (V × V')).symm.toLinearMap ∘ₗ LinearMap.inl ℂ V V')
  let K₂ : Submodule ℂ V' :=
    C.comap ((WithLp.linearEquiv 2 ℂ (V × V')).symm.toLinearMap ∘ₗ LinearMap.inr ℂ V V')
  have mem₁ : ∀ x, x ∈ K₁ ↔ pair x (0 : V') ∈ C := fun x => Iff.rfl
  have mem₂ : ∀ y, y ∈ K₂ ↔ pair (0 : V) y ∈ C := fun y => Iff.rfl
  have hK₁ : K₁ = ⊥ := by
    refine (hS K₁ fun a b x hx => ?_).resolve_right fun h => hno₂ ?_
    · rw [mem₁] at hx ⊢
      have := hst a b _ hx
      have e : sumE E E' a b (pair x (0 : V')) = pair (E a b x) (0 : V') := ext2 (by simp) (by simp)
      rwa [e] at this
    · have : pair v₁ (0 : V') ∈ C := (mem₁ _).1 (h ▸ Submodule.mem_top)
      have h' := C.sub_mem hvC this
      rwa [← hsplit, add_sub_cancel_left] at h'
  have hK₂ : K₂ = ⊥ := by
    refine (hS' K₂ fun a b x hx => ?_).resolve_right fun h => hno₁ ?_
    · rw [mem₂] at hx ⊢
      have := hst a b _ hx
      have e : sumE E E' a b (pair (0 : V) x) = pair (0 : V) (E' a b x) := ext2 (by simp) (by simp)
      rwa [e] at this
    · have : pair (0 : V) v₂ ∈ C := (mem₂ _).1 (h ▸ Submodule.mem_top)
      have h' := C.sub_mem hvC this
      rwa [← hsplit, add_sub_cancel_right] at h'

  let q₁ : C →ₗ[ℂ] V := (fstL V V').comp C.subtype
  let q₂ : C →ₗ[ℂ] V' := (sndL V V').comp C.subtype
  have b₁ : Function.Bijective q₁ := by
    refine ⟨(injective_iff_map_eq_zero q₁).2 fun w hw => ?_, fun x => ?_⟩
    · have hw' : fstL V V' (w : WithLp 2 (V × V')) = 0 := hw
      have e : (w : WithLp 2 (V × V')) = pair (0 : V) (sndL V V' w) := ext2 (by simpa using hw') (by simp)
      have : sndL V V' w ∈ K₂ := (mem₂ _).2 (e ▸ w.2)
      rw [hK₂, Submodule.mem_bot] at this
      exact Subtype.ext (by rw [e, this]; exact ext2 (by simp) (by simp))
    · obtain ⟨w, hw, rfl⟩ : x ∈ C.map (fstL V V') := hp₁ ▸ Submodule.mem_top
      exact ⟨⟨w, hw⟩, rfl⟩
  have b₂ : Function.Bijective q₂ := by
    refine ⟨(injective_iff_map_eq_zero q₂).2 fun w hw => ?_, fun x => ?_⟩
    · have hw' : sndL V V' (w : WithLp 2 (V × V')) = 0 := hw
      have e : (w : WithLp 2 (V × V')) = pair (fstL V V' w) (0 : V') := ext2 (by simp) (by simpa using hw')
      have : fstL V V' w ∈ K₁ := (mem₁ _).2 (e ▸ w.2)
      rw [hK₁, Submodule.mem_bot] at this
      exact Subtype.ext (by rw [e, this]; exact ext2 (by simp) (by simp))
    · obtain ⟨w, hw, rfl⟩ : x ∈ C.map (sndL V V') := hp₂ ▸ Submodule.mem_top
      exact ⟨⟨w, hw⟩, rfl⟩
  let f₁ : C ≃ₗ[ℂ] V := LinearEquiv.ofBijective q₁ b₁
  let f₂ : C ≃ₗ[ℂ] V' := LinearEquiv.ofBijective q₂ b₂
  refine ⟨f₁.symm.trans f₂, fun a b x => ?_⟩
  obtain ⟨w, rfl⟩ := f₁.surjective x
  have e : E a b (f₁ w) = f₁ ⟨sumE E E' a b w, hst a b w w.2⟩ := rfl
  rw [e]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl
end GlobalTheory.CompanionTheory.LowestDataIso
