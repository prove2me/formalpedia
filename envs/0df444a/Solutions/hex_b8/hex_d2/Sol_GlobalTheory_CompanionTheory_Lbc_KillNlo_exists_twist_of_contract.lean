-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lbc.KillNlo.exists_twist_of_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:52:23.501411+00:00
-- url     : https://prove2.me/submissions/1213c986-34e8-471c-8b78-f9704e136953

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_59.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraExtra
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
import Theorems.hex_47.hex_5d.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_exists_fixed_of_contract
import Theorems.hex_a4.hex_d8.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_inv_apply_mem
import Theorems.hex_02.hex_91.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_mem
import Theorems.hex_ef.hex_a4.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_mul_of_comm
import Theorems.hex_4d.hex_d9.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_iterate_twist_mul
import Theorems.hex_eb.hex_9f.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_continuous_inv_of_pow_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Filter Topology PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.KillNlo
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.Lbc.KillNlo
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (J L T : Subgroup G) (hJ : IsCompact (J : Set G)) (θ : MulAut G) (hθc : Continuous θ) {l : ℕ}
    (hl : 0 < l) (hθl : θ ^ l = 1) (hθJ : J.map θ.toMonoidHom = J) (hθL : L.map θ.toMonoidHom = L)
    (hθT : T.map θ.toMonoidHom = T) (hTc : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x)
    (hTL : ∀ s ∈ T, ∀ n ∈ L, s⁻¹ * n * s ∈ L) {t : G} (htT : t ∈ T)
    (htd : ∀ n ∈ J ⊓ L, t⁻¹ * n * t ∈ J ⊓ L)
    (hnd : ∀ n ∈ J ⊓ L, (tnorm θ l t)⁻¹ * n * tnorm θ l t ∈ J ⊓ L)
    (hns : ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ j : ℕ, ∀ n ∈ J ⊓ L, (tnorm θ l t ^ j)⁻¹ * n * tnorm θ l t ^ j ∈ U)
    {a τ : G} (ha : a ∈ J ⊓ L) (hτ : τ ∈ J ⊓ T) :
    ∃ v ∈ J, v⁻¹ * (t * a * τ) * θ v = t * τ := by
  have hconj : ∀ s ∈ J ⊓ T, ∀ n ∈ J ⊓ L, s⁻¹ * n * s ∈ J ⊓ L := fun s hs n hn =>
    ⟨J.mul_mem (J.mul_mem (J.inv_mem hs.1) hn.1) hs.1, hTL s hs.2 n hn.2⟩
  have hθS : ∀ x ∈ J ⊓ L, θ⁻¹ x ∈ J ⊓ L := fun x hx =>
    ⟨inv_apply_mem hθJ hx.1, inv_apply_mem hθL hx.2⟩
  have hcinv := continuous_inv_of_pow_eq_one hθc hl hθl

  let Ψ : G → G := fun x => θ⁻¹ (τ⁻¹ * (a⁻¹ * (t⁻¹ * x * t)) * τ)
  let φ : G → G := fun x => θ⁻¹ ((t * τ)⁻¹ * x * (t * τ))
  have hΨc : Continuous Ψ := hcinv.comp (by fun_prop)
  have hΨS : ∀ x ∈ ((J ⊓ L : Subgroup G) : Set G), Ψ x ∈ ((J ⊓ L : Subgroup G) : Set G) :=
    fun x hx => hθS _ (hconj τ hτ _ ((J ⊓ L).mul_mem ((J ⊓ L).inv_mem ha) (htd x hx)))
  have hφS : ∀ x ∈ ((J ⊓ L : Subgroup G) : Set G), φ x ∈ ((J ⊓ L : Subgroup G) : Set G) := by
    intro x hx
    refine hθS _ ?_
    have : (t * τ)⁻¹ * x * (t * τ) = τ⁻¹ * (t⁻¹ * x * t) * τ := by group
    rw [this]
    exact hconj τ hτ _ (htd x hx)
  have hid : ∀ x y, (Ψ x)⁻¹ * Ψ y = φ (x⁻¹ * y) := by
    intro x y
    show (θ⁻¹ _)⁻¹ * θ⁻¹ _ = θ⁻¹ _
    rw [← map_inv, ← map_mul]
    congr 1
    group
  have hc : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ x ∈ ((J ⊓ L : Subgroup G) : Set G), φ^[l * m] x ∈ U := by
    intro U hU h1
    obtain ⟨j, hj⟩ := hns U hU h1
    refine ⟨j, fun m hm x hx => ?_⟩
    set n := tnorm θ l t with hn
    set τ' := tnorm θ l τ with hτ'
    have hnT : n ∈ T := tnorm_mem hθT l htT
    have hτ'S : τ' ∈ J ⊓ T := ⟨tnorm_mem hθJ l hτ.1, tnorm_mem hθT l hτ.2⟩
    have hw : tnorm θ l (t * τ) = τ' * n := by
      rw [tnorm_mul_of_comm hθT hTc l htT hτ.2, hTc _ hnT _ hτ'S.2]
    have hcomm : Commute τ' n := hTc _ hτ'S.2 _ hnT
    have hiter := iterate_twist_mul θ hθl (t * τ) m x
    have hφ : φ^[l * m] x = (n ^ m)⁻¹ * ((τ' ^ m)⁻¹ * x * τ' ^ m) * n ^ m := by
      refine hiter.trans ?_
      rw [hw, hcomm.mul_pow]
      group
    rw [hφ]
    have hy : (τ' ^ m)⁻¹ * x * τ' ^ m ∈ J ⊓ L :=
      hconj _ ⟨J.pow_mem hτ'S.1 m, T.pow_mem hτ'S.2 m⟩ x hx
    have hdom : ∀ p : ℕ, ∀ y ∈ J ⊓ L, (n ^ p)⁻¹ * y * n ^ p ∈ J ⊓ L := by
      intro p
      induction p with
      | zero => intro y hy; simpa using hy
      | succ p ih =>
        intro y hy
        have := hnd _ (ih y hy)
        have e : (n ^ (p + 1))⁻¹ * y * n ^ (p + 1) = n⁻¹ * ((n ^ p)⁻¹ * y * n ^ p) * n := by
          rw [pow_succ]
          group
        rw [e]
        exact this
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : (n ^ (j + p))⁻¹ * ((τ' ^ (j + p))⁻¹ * x * τ' ^ (j + p)) * n ^ (j + p) =
        (n ^ j)⁻¹ * ((n ^ p)⁻¹ * ((τ' ^ (j + p))⁻¹ * x * τ' ^ (j + p)) * n ^ p) * n ^ j := by
      rw [pow_add n j p, (Commute.pow_pow_self n j p).eq]
      group
    rw [e]
    exact hj _ (hdom p _ hy)
  obtain ⟨v, hvJ, hv⟩ := exists_fixed_of_contract (K := (J : Set G))
    (S := ((J ⊓ L : Subgroup G) : Set G)) hJ (fun x hx => hx.1) (J ⊓ L).one_mem hΨc hΨS hφS hid hl hc
  refine ⟨v, hvJ, ?_⟩
  have hθv : θ v = τ⁻¹ * (a⁻¹ * (t⁻¹ * v * t)) * τ := by
    conv_lhs => rw [← hv]
    show θ (θ⁻¹ _) = _
    simp
  rw [hθv]
  group
end GlobalTheory.CompanionTheory.Lbc.KillNlo
