-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.Loc.fr_lat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:34.54161+00:00
-- url     : https://prove2.me/submissions/1ee1cb4e-0104-429a-9d80-c883e2d79d76

import Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Theorems.hex_55.hex_39.Thm_Formalism_MainNotions_Gaps_Loc_hom_int
import Theorems.hex_7a.hex_e9.Thm_Formalism_MainNotions_Gaps_Loc_fst_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_63.hex_f8.Thm_Formalism_MainNotions_Gaps_LG_sc_right_mem
import Theorems.hex_5d.hex_34.Thm_Formalism_MainNotions_Gaps_LG_sc_val_one
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.Loc
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.Gaps.Loc
theorem _root_.solution {k : ℕ} (w : HeightOneSpectrum (𝓞 F))
    (φ : E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F)
    (halg : ∀ a : w.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
    (Λ : Submodule (𝓞 E) (Fin k → E)) (B : GL (Fin k) E)
    (h1 : ∀ x ∈ Λ, ∀ a, (((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) a ∈ (algebraMap (𝓞 E) E).range)
    (N : ℕ) (hN : (N : 𝓞 F) ∉ w.asIdeal)
    (h2 : ∀ i, (N : E) • ((B : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i 1) ∈ Λ)
    (t : Fin k → w.adicCompletion F) :
    (∃ x ∈ Formalism.L2.Herm.locL w Λ, ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, (((bc (((RingHom.fst _ _).comp φ.toRingHom).comp (inclE (F := F) (w.adicCompletion F))) B)⁻¹ :
        GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)).mulVec t a ∈
          w.adicCompletionIntegers F := by
  set π : E ⊗[F] w.adicCompletion F →+* w.adicCompletion F := (RingHom.fst _ _).comp φ.toRingHom with hπ
  set ρ : E →+* w.adicCompletion F := π.comp (inclE (F := F) (w.adicCompletion F)) with hρ
  have hπa : ∀ s, π s = (φ s).1 := fun _ => rfl
  have hinv : (((bc ρ B)⁻¹ : GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)) =
      ((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E).map ρ := by
    rw [← map_inv]; rfl
  have hval : ((bc ρ B : GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)) =
      (B : Matrix (Fin k) (Fin k) E).map ρ := rfl
  constructor
  · rintro ⟨x, hx, hxt⟩
    have ht : t = fun a => π (x a) := funext fun a => (hxt a).symm
    rw [ht]
    clear ht hxt
    unfold Formalism.L2.Herm.locL latS at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      intro a
      have e1 : ((((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E).map ρ) *ᵥ
          (fun b => π (inclE (F := F) (w.adicCompletion F) (l b)))) a =
          ρ ((((B⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ l) a) :=
        (RingHom.map_mulVec ρ _ l a).symm
      rw [hinv, e1]
      obtain ⟨y, hy⟩ := h1 l hl a
      rw [← hy]
      exact hom_int w ρ y
    | zero =>
      intro a
      have : (fun b => π ((0 : Fin k → E ⊗[F] w.adicCompletion F) b)) = 0 := by
        funext b; simp
      rw [this, mulVec_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro a
      have : (fun b => π ((x + y) b)) = (fun b => π (x b)) + fun b => π (y b) := by
        funext b; simp
      rw [this, mulVec_add]
      exact add_mem (hx a) (hy a)
    | smul s x _ hx =>
      intro a
      have : (fun b => π ((s • x) b)) = π (s : E ⊗[F] w.adicCompletion F) • fun b => π (x b) := by
        funext b
        show π ((s : E ⊗[F] w.adicCompletion F) * x b) = π (s : E ⊗[F] w.adicCompletion F) * π (x b)
        rw [map_mul]
      rw [this, mulVec_smul]
      exact mul_mem (fst_int w φ halg _ s.2) (hx a)
  · intro hu
    set u : Fin k → w.adicCompletion F :=
      (((bc ρ B)⁻¹ : GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)) *ᵥ t with hudef
    have ht : t = (B : Matrix (Fin k) (Fin k) E).map ρ *ᵥ u := by
      rw [← hval, hudef, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have hNv : Valued.v ((N : ℕ) : w.adicCompletion F) = 1 := by
      have := Formalism.MainNotions.Gaps.LG.sc_val_one w (N : 𝓞 F) hN
      simpa using this
    have hN0 : ((N : ℕ) : w.adicCompletion F) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hNv
      exact zero_ne_one hNv
    have hNi : ((N : ℕ) : w.adicCompletion F)⁻¹ ∈ w.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hNv, inv_one]
    let s : Fin k → intV E w := fun i =>
      ⟨(1 : E) ⊗ₜ[F] (u i * ((N : ℕ) : w.adicCompletion F)⁻¹),
        Formalism.MainNotions.Gaps.LG.sc_right_mem w _ (mul_mem (hu i) hNi)⟩
    let g : Fin k → Fin k → E ⊗[F] w.adicCompletion F := fun i a =>
      inclE (F := F) (w.adicCompletion F) (((N : E) • ((B : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i 1)) a)
    refine ⟨∑ i, s i • g i, ?_, fun a => ?_⟩
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2 i, rfl⟩)
    · have hB : ∀ i, ((B : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i 1) a = (B : Matrix (Fin k) (Fin k) E) a i := by
        intro i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hterm : ∀ i, π ((s i • g i) a) = ρ ((B : Matrix (Fin k) (Fin k) E) a i) * u i := by
        intro i
        show π (((1 : E) ⊗ₜ[F] (u i * ((N : ℕ) : w.adicCompletion F)⁻¹)) * g i a) = _
        rw [map_mul, hπa ((1 : E) ⊗ₜ[F] _), halg]
        show u i * ((N : ℕ) : w.adicCompletion F)⁻¹ *
          ρ (((N : E) • ((B : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i 1)) a) = _
        rw [Pi.smul_apply, smul_eq_mul, hB, map_mul, map_natCast]
        field_simp
      rw [← hπa, Finset.sum_apply, map_sum, ht]
      simp only [hterm]
      simp [Matrix.mulVec, dotProduct]
end Formalism.MainNotions.Gaps.Loc
