-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbcKillN.killN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:50.457146+00:00
-- url     : https://prove2.me/submissions/fbf853ca-2faf-4d9e-b823-fadbe2e84da3

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_08.hex_17.Thm_GlobalTheory_CompanionTheory_LbcKillN_exists_fixed
import Theorems.hex_af.hex_3f.Thm_GlobalTheory_CompanionTheory_LbcKillN_uniq
import Theorems.hex_42.hex_99.Thm_GlobalTheory_CompanionTheory_LbcKillN_mem_of_map
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_CompanionTheory_LbcKillN_inv_mem_of_map
import Theorems.hex_9c.hex_56.Thm_GlobalTheory_CompanionTheory_LbcKillN_twist_inv_apply
import Theorems.hex_a5.hex_c2.Thm_GlobalTheory_CompanionTheory_LbcKillN_twist_pow
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_CompanionTheory_LbcKillN_isClosed_Nup
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer_lower
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
import Theorems.hex_6f.hex_41.Thm_UpperTheory_Reformulated_B_Qf33_uniq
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
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
open PositivityTheory.Lbc
namespace GlobalTheory.CompanionTheory.LbcKillN
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    PositivityTheory.Lbc.admitted k N J θ l → PositivityTheory.Lbc.GoodT k N J θ l t →
    ∀ b ∈ J, ∃ j ∈ J, ∃ a ∈ J ⊓ PositivityTheory.Lbc.Nlo k N, ∃ τ ∈ J ⊓ PositivityTheory.Lbc.Tor k N,
      j⁻¹ * (t * b) * θ j = t * a * τ := by
  intro k _ _ _ _ N J θ l t hA hG b hb
  obtain ⟨hJo, hJc, hI, hθc, hl, hθl, hθJ, hθNu, hθNl, hθT⟩ := hA
  obtain ⟨htT, hdom, hstr⟩ := hG
  letI := IsTopologicalAddGroup.rightUniformSpace k
  haveI := isUniformAddGroup_of_addCommGroup (G := k)
  haveI : T2Space k := inferInstance
  obtain ⟨s, hs, hd1, hd2, hd3⟩ := hdom 0 hl
  have hs' : torEmb k N s = t := by simpa using hs
  have d1 : ∀ n ∈ J ⊓ Nup k N, t * n * t⁻¹ ∈ J ⊓ Nup k N := by
    intro n hn
    have := hd1 n hn
    rwa [show leviEmb k (stdBlocks (ones N) (sum_ones N)) s = t from hs'] at this
  have d2 : ∀ n ∈ J ⊓ Nlo k N, t⁻¹ * n * t ∈ J ⊓ Nlo k N := by
    intro n hn
    have := hd2 n hn
    rwa [show leviEmb k (stdBlocks (ones N) (sum_ones N)) s = t from hs'] at this
  have d3 : ∀ x ∈ J ⊓ Tor k N, t⁻¹ * x * t ∈ J ⊓ Tor k N := by
    rintro _ ⟨hxJ, y, rfl⟩
    have h := (hd3 y hxJ).2
    have h' : torEmb k N (s⁻¹ * y * s) ∈ J := h
    rw [map_mul, map_mul, map_inv, hs'] at h'
    exact Subgroup.mem_inf.2 ⟨h', mul_mem (mul_mem (inv_mem htT) (show torEmb k N y ∈ Tor k N from ⟨y, rfl⟩)) htT⟩
  have nlo : ∀ σ ∈ Tor k N, ∀ n ∈ Nlo k N, σ * n * σ⁻¹ ∈ Nlo k N := by
    rintro _ ⟨y, rfl⟩ n hn
    exact (Subgroup.mem_normalizer_iff.1 (leviEmb_mem_normalizer_lower k _ y) n).1 hn
  have hmJ : J ⊓ Nlo k N ≤ J := inf_le_left
  have htJ : J ⊓ Tor k N ≤ J := inf_le_left
  have hpJ : J ⊓ Nup k N ≤ J := inf_le_left
  have hfact : ∀ x ∈ J, ∃ a ∈ J ⊓ Nlo k N, ∃ β ∈ J ⊓ Tor k N, ∃ c ∈ J ⊓ Nup k N, x = a * β * c :=
    fun x hx => hI x hx
  have huq : ∀ a ∈ Nlo k N, ∀ a' ∈ Nlo k N, ∀ β ∈ Tor k N, ∀ β' ∈ Tor k N, ∀ c ∈ Nup k N,
      ∀ c' ∈ Nup k N, a * β * c = a' * β' * c' → a = a' ∧ β = β' ∧ c = c' := uniq
  set ψ : MulAut (GL (Fin N) k) := θ * MulAut.conj t with hψ
  have ψap : ∀ x, ψ x = θ (t * x * t⁻¹) := fun x => rfl
  have ψinv : ∀ x, ψ⁻¹ x = t⁻¹ * θ⁻¹ x * t := fun x => twist_inv_apply θ t x
  have hψp : ∀ x ∈ J ⊓ Nup k N, ψ x ∈ J ⊓ Nup k N := by
    intro x hx
    have := d1 x hx
    exact ⟨mem_of_map hθJ this.1, mem_of_map hθNu this.2⟩
  have hψm : ∀ x ∈ J ⊓ Nlo k N, ψ⁻¹ x ∈ J ⊓ Nlo k N := by
    intro x hx
    rw [ψinv]
    exact d2 _ ⟨inv_mem_of_map hθJ hx.1, inv_mem_of_map hθNl hx.2⟩
  have hψt : ∀ x ∈ J ⊓ Tor k N, ψ⁻¹ x ∈ J ⊓ Tor k N := by
    intro x hx
    rw [ψinv]
    exact d3 _ ⟨inv_mem_of_map hθJ hx.1, inv_mem_of_map hθT hx.2⟩
  have hψNl : ∀ x ∈ J ⊓ Nlo k N, ψ x ∈ Nlo k N := fun x hx =>
    mem_of_map hθNl (nlo t htT x hx.2)
  have hψT : ∀ x ∈ J ⊓ Tor k N, ψ x ∈ Tor k N := fun x hx =>
    mem_of_map hθT (mul_mem (mul_mem htT hx.2) (inv_mem htT))
  have hψc : Continuous ψ := by
    have : (ψ : GL (Fin N) k → GL (Fin N) k) = fun x => θ (t * x * t⁻¹) := rfl
    rw [this]
    exact hθc.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hcpt : IsCompact ((J ⊓ Nup k N : Subgroup (GL (Fin N) k)) : Set (GL (Fin N) k)) := by
    rw [Subgroup.coe_inf]
    exact hJc.inter_right (isClosed_Nup N)
  have hsh : ∀ g : GL (Fin N) k, (∀ n : ℕ, ∃ x ∈ J ⊓ Nup k N, (ψ ^ n) x = g) → g = 1 := by
    intro g hg
    by_contra hne
    obtain ⟨s₂, hs₂, ⟨-, hsd⟩, -⟩ := hstr
    have hU : IsOpen (θ ⁻¹' ({g}ᶜ : Set (GL (Fin N) k))) := isOpen_compl_singleton.preimage hθc
    have h1U : (1 : GL (Fin N) k) ∈ θ ⁻¹' ({g}ᶜ : Set (GL (Fin N) k)) := by
      simpa using fun h => hne h.symm
    obtain ⟨j, hj⟩ := hsd _ hU h1U
    obtain ⟨x, hx, e⟩ := hg (l * j)
    rw [hψ, twist_pow θ t hθl] at e
    have hn : θ⁻¹ x ∈ KN k N J (ones N) (sum_ones N) :=
      ⟨inv_mem_of_map hθJ hx.1, inv_mem_of_map hθNu hx.2⟩
    have := hj _ hn
    rw [show leviEmb k (stdBlocks (ones N) (sum_ones N)) s₂ = tnorm θ l t from hs₂] at this
    exact this e

  obtain ⟨am, ham, β, hβ, γ, hγ, eb⟩ := hfact b⁻¹ (inv_mem hb)
  have eb' : b = γ⁻¹ * β⁻¹ * am⁻¹ := by
    rw [← inv_inv b, eb]
    group
  set m₀ : GL (Fin N) k := θ⁻¹ am⁻¹ with hm₀
  have hm₀J : m₀ ∈ J ⊓ Nlo k N := ⟨inv_mem_of_map hθJ (inv_mem ham.1), inv_mem_of_map hθNl (inv_mem ham.2)⟩
  have hθm : θ m₀ = am⁻¹ := by simp [hm₀]
  set c : GL (Fin N) k := (t⁻¹ * m₀ * t) * γ⁻¹ * β⁻¹ with hcdef
  have hcJ : c ∈ J := mul_mem (mul_mem (d2 _ hm₀J).1 (inv_mem hγ.1)) (inv_mem hβ.1)
  obtain ⟨p, hp, τ, hτ, a, ha, ec⟩ := exists_fixed hmJ htJ hpJ inf_le_right inf_le_right inf_le_right
    hfact huq hψp hψm hψt hψNl hψT hψc hcpt hsh hcJ
  have hu := d1 p hp
  refine ⟨m₀⁻¹ * (t * p * t⁻¹), mul_mem (inv_mem hm₀J.1) hu.1, τ * a * τ⁻¹,
    Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (Subgroup.mem_inf.1 hτ).1 (Subgroup.mem_inf.1 ha).1) (inv_mem (Subgroup.mem_inf.1 hτ).1),
      nlo τ (Subgroup.mem_inf.1 hτ).2 a (Subgroup.mem_inf.1 ha).2⟩, τ, hτ, ?_⟩
  have e1 : θ (m₀⁻¹ * (t * p * t⁻¹)) = am * ψ p := by
    rw [map_mul, map_inv, hθm, inv_inv, ψap]
  rw [e1]
  have e2 : (m₀⁻¹ * (t * p * t⁻¹))⁻¹ * (t * b) * (am * ψ p) = t * p⁻¹ * t⁻¹ * t * (c * ψ p) := by
    rw [eb', hcdef]
    group
  rw [e2, ec]
  group
end GlobalTheory.CompanionTheory.LbcKillN
