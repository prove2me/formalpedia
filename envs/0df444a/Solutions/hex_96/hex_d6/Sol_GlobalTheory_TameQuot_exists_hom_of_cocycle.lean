-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_hom_of_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:30:00.367494+00:00
-- url     : https://prove2.me/submissions/c48d13ef-5a55-4662-8a0f-49c896782cdb

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution : ∀ (D H : Type) [Group D] [Group H] (N M q : ℕ), 0 < N → 0 < M → ∀ (κ : D → ZMod N) (χ : D →* (ZMod N)ˣ) (d : D →* Multiplicative (ZMod M)) (φ : D) (a c : H), (∀ g h, κ (g * h) = κ g + (χ g : ZMod N) * κ h) → d φ = Multiplicative.ofAdd 1 → (χ φ : ZMod N) = (q : ZMod N) → κ (φ ^ M) = 0 → (∀ g, d g = 1 → χ g = 1) → c ^ N = 1 → a ^ M = 1 → a * c * a⁻¹ = c ^ q → ∃ f : D →* H, f φ = a ∧ ∀ g, d g = 1 → f g = c ^ (κ g).val := by
  intro D H _ _ N M q hN hM κ χ d φ a c hκ hd hχ hφM hdχ hc ha hac
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h1 : κ 1 = 0 := by simpa using hκ 1 1
  have hadd : ∀ s t : ZMod N, c ^ (s + t).val = c ^ s.val * c ^ t.val := fun s t => by
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hc]
  have hconj : ∀ (b : ℕ) (s : ZMod N), c ^ ((q : ZMod N) ^ b * s).val * a ^ b = a ^ b * c ^ s.val := by
    intro b s
    have e : ∀ b : ℕ, a ^ b * c * (a ^ b)⁻¹ = c ^ q ^ b := fun b => by
      induction b with
      | zero => simp
      | succ b ih =>
        calc a ^ (b + 1) * c * (a ^ (b + 1))⁻¹ = a ^ b * (a * c * a⁻¹) * (a ^ b)⁻¹ := by
              rw [pow_succ]; group
          _ = c ^ q ^ (b + 1) := by rw [hac, ← conj_pow, ih, ← pow_mul, pow_succ]
    rw [← Nat.cast_pow, ZMod.val_mul, ← pow_eq_pow_mod _ hc, ZMod.val_natCast, pow_mul,
      ← pow_eq_pow_mod _ hc, ← e, conj_pow]
    group
  have hcj : ∀ g e, χ e = 1 → κ (g * e * g⁻¹) = (χ g : ZMod N) * κ e := fun g e he => by
    have h0 := hκ g g⁻¹
    rw [mul_inv_cancel, h1] at h0
    rw [mul_assoc, hκ, hκ, he, Units.val_one, one_mul, mul_add, add_left_comm, ← h0, add_zero]
  have hinv : κ (φ ^ M)⁻¹ = 0 := by
    have h0 := hκ (φ ^ M)⁻¹ (φ ^ M)
    rw [inv_mul_cancel, h1, hφM, mul_zero, add_zero] at h0
    exact h0.symm
  let Φ : D → ℕ → H := fun g b => c ^ (κ (g * (φ ^ b)⁻¹)).val * a ^ b
  have hper : ∀ g b j, Φ g (b + M * j) = Φ g b := fun g b j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      simp only [Φ]
      rw [mul_add, mul_one, ← add_assoc, pow_add a _ M, ha, mul_one, add_comm _ M, pow_add φ M,
        mul_inv_rev, ← mul_assoc, hκ, hinv, mul_zero, add_zero]
  have hmod : ∀ g b, Φ g (b % M) = Φ g b := fun g b => by
    rw [← hper g (b % M) (b / M), Nat.mod_add_div]
  have hker : ∀ g, χ (g * (φ ^ (d g).toAdd.val)⁻¹) = 1 := fun g => hdχ _ (by
    rw [map_mul, map_inv, map_pow, hd, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    simp)
  refine ⟨MonoidHom.mk' (fun g => Φ g (d g).toAdd.val) fun g h => ?_, ?_, fun g hg => ?_⟩
  · rw [map_mul, toAdd_mul, ZMod.val_add, hmod]
    have e1 := hker g
    have e2 := hker h
    generalize (d g).toAdd.val = b at *
    generalize (d h).toAdd.val = b' at *
    simp only [Φ]
    have e : g * h * (φ ^ (b + b'))⁻¹ = g * (φ ^ b)⁻¹ * (φ ^ b * (h * (φ ^ b')⁻¹) * (φ ^ b)⁻¹) := by
      rw [pow_add]; group
    rw [e, hκ, e1, Units.val_one, one_mul, hcj _ _ e2, map_pow, Units.val_pow_eq_pow_val, hχ, hadd,
      pow_add a, mul_assoc, ← mul_assoc _ (a ^ b), hconj]
    simp only [mul_assoc]
  · change Φ φ (d φ).toAdd.val = a
    rw [hd, toAdd_ofAdd, ← Nat.cast_one, ZMod.val_natCast, hmod]
    simp [Φ, h1]
  · change Φ g (d g).toAdd.val = _
    simp [Φ, hg]
end GlobalTheory.TameQuot
