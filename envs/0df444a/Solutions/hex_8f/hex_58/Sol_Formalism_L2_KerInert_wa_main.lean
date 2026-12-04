-- Prove2me | solution 1 for Formalism.L2.KerInert.wa_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:12.421488+00:00
-- url     : https://prove2.me/submissions/eb3a6cef-62e4-4e3a-8ee6-9910879cfe5a

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Theorems.hex_10.hex_62.Thm_Formalism_L2_KerInert_wa_std_fg
import Theorems.hex_63.hex_e4.Thm_Formalism_L2_KerInert_wa_le_loc
import Theorems.hex_58.hex_33.Thm_Formalism_L2_KerInert_wa_natCast_smul_mem
import Theorems.hex_5a.hex_78.Thm_Formalism_L2_KerInert_wa_denom
import Theorems.hex_d5.hex_96.Thm_Formalism_L2_KerInert_wa_unimod
import Theorems.hex_59.hex_77.Thm_Formalism_L2_KerInert_wa_unitary
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
import Theorems.hex_40.hex_68.Thm_unimodular_genus_unique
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert
theorem _root_.solution (hWA : WAPlaces) (hCM : PI.UG.IsCMUnram E) (p : ℕ) (hp : p.Prime) (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (hL : Formalism.BasicNotions.IsSDLat E n L) :
    ∃ (γ : Matrix.unitaryGroup (Fin n) E) (M : Submodule (𝓞 E) (Fin n → E)),
      Formalism.BasicNotions.IsSDLat E n M ∧
      (∃ s : ℕ, Nat.Coprime s p ∧ (∀ x ∈ PI.UG.stdLat E n, (s : E) • x ∈ M) ∧
        ∀ x ∈ M, (s : E) • x ∈ PI.UG.stdLat E n) ∧
      L = Formalism.BasicNotions.SDLat.smulLat (γ : Matrix (Fin n) (Fin n) E) M := by
  have hLat : Submodule.IsLattice E L := ⟨hL.1, hL.2.1⟩
  have hUni : PI.UG.IsUnimodular (PI.UG.hStd E n) L := wa_unimod hL
  have hGen := unimodular_genus_unique E n hCM L hLat hUni
  obtain ⟨γ, hγ, hγP⟩ := hWA E hCM p hp n L (fun P hP _ => hGen P hP)
  have hγ' : ∀ x y, PI.UG.hStd E n (γ x) (γ y) = PI.UG.hStd E n x y := hγ
  have e : ∀ x y, Formalism.BasicNotions.stdH E n (γ x) (γ y) = Formalism.BasicNotions.stdH E n x y := hγ'
  set M : Submodule (𝓞 E) (Fin n → E) :=
    L.comap ((γ : (Fin n → E) →ₗ[E] (Fin n → E)).restrictScalars (𝓞 E)) with hMdef
  have hMmem : ∀ x, x ∈ M ↔ γ x ∈ L := fun x => Iff.rfl
  have hMmap : M = L.map ((γ.symm : (Fin n → E) →ₗ[E] (Fin n → E)).restrictScalars (𝓞 E)) := by
    ext x
    rw [hMmem, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨γ x, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hMfg : M.FG := by
    rw [hMmap]
    exact hL.1.map _
  have hγs : ∀ (s : 𝓞 E) (x : Fin n → E), γ (s • x) = s • γ x := by
    intro s x
    rw [← algebraMap_smul E s x, map_smul, algebraMap_smul]
  refine ⟨⟨LinearMap.toMatrix' (γ : (Fin n → E) →ₗ[E] (Fin n → E)), wa_unitary γ hγ⟩, M, ?_, ?_, ?_⟩
  · refine ⟨hMfg, ?_, ?_⟩
    · rw [eq_top_iff]
      intro v _
      have hv : γ v ∈ Submodule.span E (L : Set (Fin n → E)) := by
        rw [hL.2.1]
        trivial
      have h2 : γ.symm (γ v) ∈
          (Submodule.span E (L : Set (Fin n → E))).map (γ.symm : (Fin n → E) →ₗ[E] (Fin n → E)) :=
        Submodule.mem_map_of_mem hv
      rw [Submodule.map_span] at h2
      simp only [LinearEquiv.symm_apply_apply] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨y, hy, rfl⟩
      show γ (γ.symm y) ∈ L
      simpa using hy
    · intro y
      rw [hMmem, hL.2.2 (γ y)]
      constructor
      · intro h x hx
        rw [← e]
        exact h _ hx
      · intro h x' hx'
        have hm : γ.symm x' ∈ M := by
          show γ (γ.symm x') ∈ L
          simpa using hx'
        have := h _ hm
        rw [← e, LinearEquiv.apply_symm_apply] at this
        exact this
  · have hstd : ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P →
        PI.UG.stdLat E n ≤ PI.UG.loc (K := E) P M := by
      intro P hP hpP x hx
      have hx1 : x ∈ PI.UG.loc (K := E) P (PI.UG.stdLat E n) := wa_le_loc P _ hx
      have hx2 : γ x ∈ PI.UG.gmap γ (PI.UG.loc (K := E) P (PI.UG.stdLat E n)) :=
        Submodule.mem_map_of_mem (f := (γ : (Fin n → E) →ₗ[E] (Fin n → E)).restrictScalars (𝓞 E)) hx1
      rw [hγP P hP hpP] at hx2
      obtain ⟨s, hs, hsx⟩ := hx2
      refine ⟨s, hs, ?_⟩
      show γ (s • x) ∈ L
      rw [hγs]
      exact hsx
    have hM : ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P →
        M ≤ PI.UG.loc (K := E) P (PI.UG.stdLat E n) := by
      intro P hP hpP x hx
      have hx1 : γ x ∈ PI.UG.loc (K := E) P L := wa_le_loc P L hx
      rw [← hγP P hP hpP] at hx1
      obtain ⟨y, hy, hyx⟩ := hx1
      have : y = x := γ.injective hyx
      rw [← this]
      exact hy
    obtain ⟨s1, hs1, h1⟩ := wa_denom p hp (PI.UG.stdLat E n) M (wa_std_fg n) hstd
    obtain ⟨s2, hs2, h2⟩ := wa_denom p hp M (PI.UG.stdLat E n) hMfg hM
    refine ⟨s1 * s2, Nat.Coprime.mul_left hs1 hs2, ?_, ?_⟩
    · intro x hx
      rw [Nat.cast_mul, mul_comm, mul_smul]
      exact wa_natCast_smul_mem M s2 (h1 x hx)
    · intro x hx
      rw [Nat.cast_mul, mul_smul]
      exact wa_natCast_smul_mem _ s1 (h2 x hx)
  · show L = M.map ((Matrix.toLin' (LinearMap.toMatrix' (γ : (Fin n → E) →ₗ[E] (Fin n → E)))).restrictScalars (𝓞 E))
    rw [Matrix.toLin'_toMatrix', hMdef, Submodule.map_comap_eq_of_surjective]
    exact γ.surjective
end Formalism.L2.KerInert
