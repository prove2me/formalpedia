-- Prove2me | solution 2 for GlobalTheory.St.G.LvlZero.level_conj_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:09.552982+00:00
-- url     : https://prove2.me/submissions/10473821-497b-4772-a81d-f5c7a79a2719

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryOfFiniteSupportStatement
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlaceStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_48.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitaryStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalLevelCharacterMatchAtTypePrimeStatement
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocalStatement
import Definitions.hex_f3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepLevelTLat
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharacters
import Theorems.hex_cb.hex_13.Thm_GlobalTheory_St_G_LvlZero_not_both_mem
import Theorems.hex_a2.hex_37.Thm_GlobalTheory_St_G_LvlZero_finite_mem
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_St_G_LvlZero_prVec_sub_one_mulVec
import Theorems.hex_3c.hex_6e.Thm_GlobalTheory_St_G_LvlZero_mem_hat_of_loc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_78.hex_a7.Thm_GlobalTheory_St_G_Carry_prVec_single_self
import Theorems.hex_dc.hex_33.Thm_GlobalTheory_St_G_stepLevel_tLat
import Theorems.hex_79.hex_f9.Thm_GlobalTheory_T_adelicLatticeFrame_condition_character_local
import Theorems.hex_4d.hex_47.Thm_GlobalTheory_T_adelicLattice_carry_iff_forall_place
import Theorems.hex_ee.hex_11.Thm_GlobalTheory_T_dual_lattice_local_characterization
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_T_exists_adelic_unitary_of_finite_support
import Theorems.hex_ba.hex_3d.Thm_GlobalTheory_T_isLocallySelfDual_of_hermitianLatticeOfLevel
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_T_local_level_character_match_at_type_prime
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_T_mem_adelicSpanOfLattice_iff_forall_place
import Theorems.hex_49.hex_66.Thm_GlobalTheory_T_trivial_on_dual_quotient_iff_mem_localUnitary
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LvlZero
set_option maxHeartbeats 2000000
namespace GlobalTheory.St.G.LvlZero
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f t k a sk fc : ℕ) (gp : Fin 2 → ℕ) (S : StepLevel F E cm.sig J T f {v : HeightOneSpectrum (𝓞 F) | (gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal}) (G : GLoc F E cm.sig gp) (Gl : GLev S G a t 0 sk fc false), k = n → a = n → sk = n → fc = n → T.Prime → (∀ i, (gp i).Prime) → gp 0 ≠ gp 1 → (∀ i, T ≠ gp i) → (∀ i, SplitsIn E (gp i)) → SplitsIn E T → Module.finrank ℚ E = 2 * f → ∀ (Fr : AdFrame cm.sig J (hat F S.Lb) (gp 0 * gp 1) k), ∃ κ : UPts cm.sig J (Ad F), κ.1 ∈ stabGL (hat F S.Lb) ∧ ∀ y : UPts cm.sig J (Ad F), (Fr.InK y.1 ↔ ((κ⁻¹ * y * κ : UPts cm.sig J (Ad F)) : GL _ _) ∈ S.U) ∧ ∀ hy : ((κ⁻¹ * y * κ : UPts cm.sig J (Ad F)) : GL _ _) ∈ S.U, Fr.chi y.1 = ((S.chi ⟨_, hy⟩ : ℂˣ) : ℂ) := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f t k a sk fc gp S G Gl hk ha hsk hfc hT hgp hne hTg hsplit hsplitT hdeg Fr
  classical
  have hL : IsLat S.Lb := ⟨S.Lb_fin, S.Lb_span⟩
  have hTL : TLat cm.sig J T f S.Lb := GlobalTheory.St.G.stepLevel_tLat F E n cm.sig J T f _ S
  have hD := GlobalTheory.T.dual_lattice_local_characterization F E cm n J hJ hdet S.Lb hL
  have hLD : IsLat (dualL cm.sig J S.Lb) := hD.1
  have hsd : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∉ v.asIdeal →
      ∀ x, x ∈ loc v (dualL cm.sig J S.Lb) ↔ x ∈ loc v S.Lb := by
    intro v hv x
    rw [hD.2.1 v x]
    exact (GlobalTheory.T.isLocallySelfDual_of_hermitianLatticeOfLevel F E cm n J hJ hdet T f S.Lb hTL v hv x).symm
  have hlevI : ∀ v (g : GL (Fin n) (E ⊗[F] v.adicCompletion F)), g ∈ levelVL cm.sig J v S.Lb ↔
      g ∈ UPts cm.sig J (v.adicCompletion F) ∧ g ∈ stabGL (loc v S.Lb) := fun v g => Iff.rfl
  have hQauto : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∉ v.asIdeal →
      ∀ g : GL (Fin n) (E ⊗[F] v.adicCompletion F), g ∈ stabGL (loc v S.Lb) →
      ∀ x ∈ loc v (dualL cm.sig J S.Lb), (g.1 - 1) *ᵥ x ∈ loc v S.Lb := by
    intro v hv g hg x hx
    rw [hsd v hv] at hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact Submodule.sub_mem _ ((hg x).mp hx) hx

  have gm := fun (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (hv : (gp i : 𝓞 F) ∈ v.asIdeal) =>
    GlobalTheory.T.local_level_character_match_at_type_prime F E cm n J hJ hdet T f t k a sk fc gp S G Gl hk ha hsk hfc hT hgp hne hTg hsplit Fr i v hv
  choose κl hκl hκs using gm
  let hf : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (E ⊗[F] v.adicCompletion F) := fun v =>
    if h0 : (gp 0 : 𝓞 F) ∈ v.asIdeal then κl 0 v h0
    else if h1 : (gp 1 : 𝓞 F) ∈ v.asIdeal then κl 1 v h1 else 1
  have hf_g : ∀ i v (h : (gp i : 𝓞 F) ∈ v.asIdeal), hf v = κl i v h := by
    intro i v h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [hf, dif_pos h]
    · have h0 : (gp 0 : 𝓞 F) ∉ v.asIdeal := fun h0 => not_both_mem (hgp 0) (hgp 1) hne v h0 h
      simp only [hf, dif_neg h0, dif_pos h]
  have hf_one : ∀ v, (gp 0 : 𝓞 F) ∉ v.asIdeal → (gp 1 : 𝓞 F) ∉ v.asIdeal → hf v = 1 := by
    intro v h0 h1
    simp only [hf, dif_neg h0, dif_neg h1]
  have hf_lev : ∀ v, hf v ∈ levelVL cm.sig J v S.Lb := by
    intro v
    by_cases h0 : (gp 0 : 𝓞 F) ∈ v.asIdeal
    · rw [hf_g 0 v h0]; exact hκl 0 v h0
    by_cases h1 : (gp 1 : 𝓞 F) ∈ v.asIdeal
    · rw [hf_g 1 v h1]; exact hκl 1 v h1
    rw [hf_one v h0 h1]; exact Subgroup.one_mem _
  have hfin : {v | hf v ≠ 1}.Finite := by
    refine ((finite_mem (hgp 0).ne_zero).union (finite_mem (hgp 1).ne_zero)).subset ?_
    intro v hv
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
    exact hv (hf_one v hc.1 hc.2)
  obtain ⟨x0, hx0, hx0v⟩ := GlobalTheory.T.exists_adelic_unitary_of_finite_support F E n cm.sig J hf (fun v => ((hlevI v _).mp (hf_lev v)).1) hfin
  let κ : UPts cm.sig J (Ad F) := ⟨x0, hx0⟩
  have hκv : ∀ v, bc (prV (E := E) v) (κ : GL (Fin n) (E ⊗[F] Ad F)) = hf v := hx0v
  refine ⟨κ, ?_, ?_⟩
  · exact (GlobalTheory.T.adelicLattice_carry_iff_forall_place F E n S.Lb S.Lb hL hL x0).mpr (fun v x => by
      rw [hx0v v]; exact ((hlevI v _).mp (hf_lev v)).2 x)
  intro y
  have hbcUP : ∀ v, bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ UPts cm.sig J (v.adicCompletion F) :=
    fun v => Formalism.UG.P.afsplit_bc_mem cm.sig J v _ y.2
  have hwv : ∀ v, bc (prV (E := E) v) ((κ⁻¹ * y * κ : UPts cm.sig J (Ad F)) : GL (Fin n) (E ⊗[F] Ad F)) =
      (hf v)⁻¹ * bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) * hf v := by
    intro v
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hκv]
  have hconj : ∀ v, (hf v)⁻¹ * bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) * hf v ∈ levelVL cm.sig J v S.Lb →
      bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ levelVL cm.sig J v S.Lb := by
    intro v h
    have := (levelVL cm.sig J v S.Lb).mul_mem ((levelVL cm.sig J v S.Lb).mul_mem (hf_lev v) h)
      ((levelVL cm.sig J v S.Lb).inv_mem (hf_lev v))
    simpa [mul_assoc] using this

  have hA : (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (hat F S.Lb) ↔
      ∀ v, bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (loc v S.Lb) :=
    GlobalTheory.T.adelicLattice_carry_iff_forall_place F E n S.Lb S.Lb hL hL y
  have hB : (∀ x, (∀ z ∈ hat F S.Lb, hR cm.sig J (Ad F) z x ∈ OAd F E) → (y.1.1 - 1) *ᵥ x ∈ hat F S.Lb) ↔
      ∀ v, ∀ x ∈ loc v (dualL cm.sig J S.Lb),
        ((bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F))).1 - 1) *ᵥ x ∈ loc v S.Lb := by
    constructor
    · intro h v x hx
      have hx' := mem_hat_of_loc hLD v x hx
      have h1 := h _ ((hD.2.2 _).mp hx')
      rw [GlobalTheory.T.mem_adelicSpanOfLattice_iff_forall_place F E n S.Lb hL] at h1
      have h2 := h1 v
      rwa [prVec_sub_one_mulVec, GlobalTheory.St.G.Carry.prVec_single_self] at h2
    · intro h x hx
      have hx' := (hD.2.2 x).mpr hx
      rw [GlobalTheory.T.mem_adelicSpanOfLattice_iff_forall_place F E n _ hLD] at hx'
      rw [GlobalTheory.T.mem_adelicSpanOfLattice_iff_forall_place F E n S.Lb hL]
      intro v
      rw [prVec_sub_one_mulVec]
      exact h v _ (hx' v)
  have hIL := fun (hs : (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (hat F S.Lb)) =>
    GlobalTheory.T.adelicLatticeFrame_condition_character_local F E cm n J hJ hdet k gp S.Lb Fr hgp hne hL S.Lb_int y.1 hs
  have hK : Fr.InK y.1 ↔ ∀ v, bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (loc v S.Lb) ∧
      (∀ x ∈ loc v (dualL cm.sig J S.Lb),
        ((bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F))).1 - 1) *ᵥ x ∈ loc v S.Lb) ∧
      ((gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal →
        Fr.LocK S.Lb v (bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)))) := by
    unfold AdFrame.InK
    constructor
    · rintro ⟨hs, hq, hc⟩
      have hs' := hA.mp hs
      have hq' := hB.mp hq
      have hc' := (hIL hs).1.mp hc
      intro v
      refine ⟨hs' v, hq' v, ?_⟩
      rintro (h | h)
      · exact hc' 0 v h
      · exact hc' 1 v h
    · intro h
      have hs := hA.mpr (fun v => (h v).1)
      refine ⟨hs, hB.mpr (fun v => (h v).2.1), (hIL hs).1.mpr ?_⟩
      intro i v hv
      refine (h v).2.2 ?_
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact Or.inl hv
      · exact Or.inr hv
  have hloc : ∀ v, bc (prV (E := E) v) ((κ⁻¹ * y * κ : UPts cm.sig J (Ad F)) : GL (Fin n) (E ⊗[F] Ad F)) ∈ S.Uloc v ↔
      (bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (loc v S.Lb) ∧
      (∀ x ∈ loc v (dualL cm.sig J S.Lb),
        ((bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F))).1 - 1) *ᵥ x ∈ loc v S.Lb) ∧
      ((gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal →
        Fr.LocK S.Lb v (bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F))))) := by
    intro v
    rw [hwv v]
    by_cases hb : (gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨i, hi⟩ : ∃ i, (gp i : 𝓞 F) ∈ v.asIdeal := hb.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
      have hTv : (T : 𝓞 F) ∉ v.asIdeal := fun hT' => not_both_mem hT (hgp i) (hTg i) v hT' hi
      have sp := hκs i v hi
      rw [← hf_g i v hi] at sp
      constructor
      · intro hu
        have hl := hconj v (S.Uloc_lev v hu)
        have hl' := (hlevI v _).mp hl
        exact ⟨hl'.2, hQauto v hTv _ hl'.2, fun _ => ((sp _ hl).1).mpr hu⟩
      · rintro ⟨hs, -, hkk⟩
        have hl : bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ levelVL cm.sig J v S.Lb :=
          (hlevI v _).mpr ⟨hbcUP v, hs⟩
        exact ((sp _ hl).1).mp (hkk hb)
    · have h0 : (gp 0 : 𝓞 F) ∉ v.asIdeal := fun h => hb (Or.inl h)
      have h1 : (gp 1 : 𝓞 F) ∉ v.asIdeal := fun h => hb (Or.inr h)
      rw [hf_one v h0 h1, inv_one, one_mul, mul_one]
      by_cases hTv : (T : 𝓞 F) ∈ v.asIdeal
      · have fu := GlobalTheory.T.trivial_on_dual_quotient_iff_mem_localUnitary F E cm n J hJ hdet T f _ S hT hsplitT hdeg v hTv
        constructor
        · intro hu
          have hl := S.Uloc_lev v hu
          exact ⟨((hlevI v _).mp hl).2, (fu _ hl).mpr hu, fun h => absurd h hb⟩
        · rintro ⟨hs, hq, -⟩
          have hl : bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ levelVL cm.sig J v S.Lb :=
            (hlevI v _).mpr ⟨hbcUP v, hs⟩
          exact (fu _ hl).mp hq
      · rw [S.Uloc_hyp v hb hTv]
        constructor
        · intro hl
          have hl' := (hlevI v _).mp hl
          exact ⟨hl'.2, hQauto v hTv _ hl'.2, fun h => absurd h hb⟩
        · rintro ⟨hs, -, -⟩
          exact (hlevI v _).mpr ⟨hbcUP v, hs⟩
  have hU : ((κ⁻¹ * y * κ : UPts cm.sig J (Ad F)) : GL (Fin n) (E ⊗[F] Ad F)) ∈ S.U ↔
      ∀ v, bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (loc v S.Lb) ∧
      (∀ x ∈ loc v (dualL cm.sig J S.Lb),
        ((bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F))).1 - 1) *ᵥ x ∈ loc v S.Lb) ∧
      ((gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal →
        Fr.LocK S.Lb v (bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)))) := by
    rw [S.U_eq]
    constructor
    · rintro ⟨-, h⟩ v
      exact (hloc v).mp (h v)
    · intro h
      exact ⟨(κ⁻¹ * y * κ).2, fun v => (hloc v).mpr (h v)⟩
  refine ⟨hK.trans hU.symm, ?_⟩
  intro hy
  have hall := hU.mp hy
  have hs : (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ stabGL (hat F S.Lb) := hA.mpr (fun v => (hall v).1)
  rw [(hIL hs).2, Gl.chi_eq ⟨_, hy⟩]
  refine Finset.prod_congr rfl (fun i _ => finprod_congr (fun v => finprod_congr (fun h => ?_)))
  have hb : (gp 0 : 𝓞 F) ∈ v.asIdeal ∨ (gp 1 : 𝓞 F) ∈ v.asIdeal := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact Or.inl h
    · exact Or.inr h
  have hl : bc (prV (E := E) v) (y : GL (Fin n) (E ⊗[F] Ad F)) ∈ levelVL cm.sig J v S.Lb :=
    (hlevI v _).mpr ⟨hbcUP v, (hall v).1⟩
  rw [(hκs i v h _ hl).2 ((hall v).2.2 hb)]
  dsimp only
  rw [hwv v, hf_g i v h]
end GlobalTheory.St.G.LvlZero
