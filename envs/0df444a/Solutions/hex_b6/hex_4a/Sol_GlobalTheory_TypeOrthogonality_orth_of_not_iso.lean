-- Prove2me | solution 1 for GlobalTheory.TypeOrthogonality.orth_of_not_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:10.953135+00:00
-- url     : https://prove2.me/submissions/078256d2-6d25-412d-9bcf-a74a4aa3f9ee

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_4d.hex_e0.Thm_GlobalTheory_TypeOrthogonality_rt_rt_inv
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_TypeOrthogonality_proj_unique
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_TypeOrthogonality_proj_all
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W} {B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ}
namespace GlobalTheory.TypeOrthogonality
theorem _root_.solution (hB : Good ρ B) (hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}))
    {U U' : Submodule ℂ (GAf L n → W)} (hU : NG.IsIrrRep ρ U) (hU' : NG.IsIrrRep ρ U')
    (hne : ¬ NG.IsoRep U U') : ∀ u ∈ U, ∀ w ∈ U', B u w = 0 := by
  classical

  let Z : Submodule ℂ (GAf L n → W) :=
    { carrier := {u | u ∈ U ∧ ∀ w ∈ U', B u w = 0}
      zero_mem' := ⟨U.zero_mem, fun w _ => by simp⟩
      add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun w hw => by simp [ha.2 w hw, hb.2 w hw]⟩
      smul_mem' := fun c u hu => ⟨U.smul_mem c hu.1, fun w hw => by simp [hu.2 w hw]⟩ }
  have hZ : NG.IsSubrep ρ Z := by
    refine ⟨fun u hu => hU.1.le hu.1, fun h u hu => ⟨hU.1.stable h u hu.1, fun w hw => ?_⟩⟩
    rw [← rt_rt_inv h w, (hB _ (hU.1.le hu.1) _ (hU'.1.le (hU'.1.stable _ w hw))).2.2 h]
    exact hu.2 _ (hU'.1.stable _ w hw)
  rcases hU.2.2 Z hZ (fun u hu => hu.1) with h0 | hall
  swap
  · intro u hu w hw
    have : u ∈ Z := hall ▸ hu
    exact this.2 w hw
  exfalso
  apply hne
  have hex : ∀ u : U, ∃ p, p ∈ U' ∧ ∀ w ∈ U', B ((u : GAf L n → W) - p) w = 0 := fun u => by
    obtain ⟨p, hp, h⟩ := proj_all hB hfin hU'.1 u (hU.1.le u.2)
    exact ⟨p, hp, h⟩
  have uniq : ∀ (u : GAf L n → W) (p q : GAf L n → W), p ∈ U' → q ∈ U' → (∀ w ∈ U', B (u - p) w = 0) →
      (∀ w ∈ U', B (u - q) w = 0) → p = q := fun u p q hp hq h1 h2 => proj_unique hB hU'.1.le hp hq h1 h2
  let φ : U →ₗ[ℂ] U' :=
    { toFun := fun u => ⟨Classical.choose (hex u), (Classical.choose_spec (hex u)).1⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        refine uniq ((a : GAf L n → W) + b) _ _ (Classical.choose_spec (hex (a + b))).1
          (U'.add_mem (Classical.choose_spec (hex a)).1 (Classical.choose_spec (hex b)).1)
          ?_ ?_
        · simpa using (Classical.choose_spec (hex (a + b))).2
        · intro w hw
          have e : (a : GAf L n → W) + b - (Classical.choose (hex a) + Classical.choose (hex b)) =
            ((a : GAf L n → W) - Classical.choose (hex a)) + (b - Classical.choose (hex b)) := by abel
          rw [e, map_add, LinearMap.add_apply, (Classical.choose_spec (hex a)).2 w hw,
            (Classical.choose_spec (hex b)).2 w hw, add_zero]
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [Submodule.coe_smul, RingHom.id_apply]
        refine uniq (c • (a : GAf L n → W)) _ _ (Classical.choose_spec (hex (c • a))).1
          (U'.smul_mem c (Classical.choose_spec (hex a)).1) ?_ ?_
        · simpa using (Classical.choose_spec (hex (c • a))).2
        · intro w hw
          rw [← smul_sub, map_smulₛₗ, LinearMap.smul_apply, (Classical.choose_spec (hex a)).2 w hw, smul_zero] }
  have hφ : ∀ u : U, ∀ w ∈ U', B ((u : GAf L n → W) - (φ u : GAf L n → W)) w = 0 :=
    fun u => (Classical.choose_spec (hex u)).2
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h1 := hφ u
    rw [hu] at h1
    have hz : (u : GAf L n → W) ∈ Z := ⟨u.2, fun w hw => by simpa using h1 w hw⟩
    rw [h0] at hz
    simp only [Submodule.mem_bot] at hz ⊢
    exact Subtype.ext hz
  have heq : ∀ (h : GAf L n) (f f' : U), (f' : GAf L n → W) = NG.rt L n h (f : GAf L n → W) →
      ((φ f' : U') : GAf L n → W) = NG.rt L n h ((φ f : U') : GAf L n → W) := by
    intro h f f' e
    refine uniq (f' : GAf L n → W) _ _ (φ f').2 (hU'.1.stable h _ (φ f).2) (hφ f') fun w hw => ?_
    have hm : (f : GAf L n → W) - (φ f : GAf L n → W) ∈ NG.AFall L n ρ :=
      (NG.AFall L n ρ).sub_mem (hU.1.le f.2) (hU'.1.le (φ f).2)
    rw [e, ← map_sub, ← rt_rt_inv h w, (hB _ hm _ (hU'.1.le (hU'.1.stable _ w hw))).2.2 h]
    exact hφ f _ (hU'.1.stable _ w hw)
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    let R : Submodule ℂ (GAf L n → W) := (LinearMap.range φ).map U'.subtype
    have hR : NG.IsSubrep ρ R := by
      refine ⟨fun x hx => ?_, fun h x hx => ?_⟩
      · obtain ⟨y, -, rfl⟩ := hx
        exact hU'.1.le y.2
      · obtain ⟨y, ⟨f, rfl⟩, rfl⟩ := hx
        refine ⟨φ ⟨NG.rt L n h f, hU.1.stable h _ f.2⟩, ⟨_, rfl⟩, ?_⟩
        exact heq h f _ rfl
    have hRle : R ≤ U' := fun x hx => by
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    rcases hU'.2.2 R hR hRle with hb | ht
    · exfalso
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).1 hU.2.1
      have : ((φ ⟨x, hx⟩ : U') : GAf L n → W) ∈ R := ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      have h2 : φ ⟨x, hx⟩ = 0 := Subtype.ext this
      rw [← map_zero φ] at h2
      exact hx0 (congrArg Subtype.val (hinj h2))
    · rw [eq_top_iff]
      rintro y -
      have : (y : GAf L n → W) ∈ R := by rw [ht]; exact y.2
      obtain ⟨z, hz, hzy⟩ := this
      have hzy' : z = y := Subtype.ext hzy
      subst hzy'
      exact hz
  exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun h f f' e => heq h f f' e⟩
end GlobalTheory.TypeOrthogonality
