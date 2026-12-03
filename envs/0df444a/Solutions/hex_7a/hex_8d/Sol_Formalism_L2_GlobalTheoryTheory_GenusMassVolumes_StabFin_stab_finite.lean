-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.stab_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:45:37.847978+00:00
-- url     : https://prove2.me/submissions/1092fb90-675a-48c2-8ea0-5ea2538549d5

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_bb.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_den_fin
import Theorems.hex_15.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_incl_den
import Theorems.hex_ad.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_core
import Theorems.hex_fe.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_unit_bound
import Theorems.hex_ab.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_latHat_up
import Theorems.hex_cb.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_latHat_low
import Theorems.hex_2d.hex_62.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_finMat_rat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution (W : Formalism.BasicNotions.HSpace E) (σ : E →ₐ[F] E) (hσ : ∀ a, σ a = star a)
    (hτs : ∀ τ : E →+* ℂ, ∀ a, τ (star a) = starRingEnd ℂ (τ a))
    (hW : W.SigOK) (hsig : ∀ τ, W.sig τ = (W.rank, 0))
    (K : Subgroup (HA (AF F) σ W.gram))
    (hK : ∀ k ∈ K, ∀ y ∈ latHat F E (crd W), (finMat σ W.gram k).mulVec y ∈ latHat F E (crd W))
    (g : HA (AF F) σ W.gram) : (Unfold.stab (GamG σ W.gram) K g).Finite := by
  classical
  have hmem : ∀ γ : GamG σ W.gram, ∃ u ∈ Formalism.UG.UJ (σ : E →+* E) W.gram,
      Formalism.UG.bc (inclR (AF F)) u = HA.mat (AF F) σ W.gram (γ : HA (AF F) σ W.gram) :=
    fun γ => Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp γ.2)
  choose u hu hbc using hmem
  set Gm := finMat σ W.gram g with hGm
  set Gi := finMat σ W.gram g⁻¹ with hGi
  have hGG : Gm * Gi = 1 := by rw [hGm, hGi, ← finMat_mul, mul_inv_cancel, finMat_one]
  obtain ⟨d1, hd1n, hd1⟩ := den_fin (F := F) (E := E) (fun p : Fin W.rank × Fin W.rank => Gi p.1 p.2)
  obtain ⟨d2, hd2n, hd2⟩ := den_fin (F := F) (E := E) (fun p : Fin W.rank × Fin W.rank => Gm p.1 p.2)
  obtain ⟨c, hcn, hup⟩ := latHat_up (F := F) W
  obtain ⟨c', hc'n, hlow⟩ := latHat_low (F := F) W
  obtain ⟨Dd, hDn, hD⟩ := incl_den (F := F) (E := E)
  obtain ⟨B, hB0, hB⟩ := unit_bound W (σ : E →+* E) hσ hτs hW hsig
  set s : F := (Dd : F) * ((c : F) * (d2 : F) * ((c' : F) * (d1 : F))) with hs
  have hne : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h0 => hx (by exact_mod_cast h0)
  have hs0 : s ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (hne _ hDn) (mul_ne_zero (mul_ne_zero (hne _ hcn) (hne _ hd2n))
      (mul_ne_zero (hne _ hc'n) (hne _ hd1n)))
  have hint : ∀ γ ∈ Unfold.stab (GamG σ W.gram) K g, ∀ i j,
      IsIntegral ℤ (s • (u γ : Matrix (Fin W.rank) (Fin W.rank) E) i j) := by
    intro γ hγ i j
    have hC : ∀ y ∈ latHat F E (crd W),
        (Gi * finMat σ W.gram (γ : HA (AF F) σ W.gram) * Gm).mulVec y ∈ latHat F E (crd W) := by
      intro y hy
      have h1 := hK _ hγ y hy
      rwa [finMat_mul, finMat_mul, ← Matrix.mul_assoc] at h1
    have h2 := core _ c c' d1 d2 hup hlow Gm Gi hGG (fun i j => hd1 (i, j)) (fun i j => hd2 (i, j)) _ hC i j
    rw [finMat_rat σ W.gram (u γ) _ (hbc γ), Matrix.map_apply, ← TensorProduct.tmul_smul] at h2
    have h3 := hD _ h2
    rwa [smul_smul] at h3
  have hS := NumberField.Embeddings.finite_of_norm_le (K := E) (A := ℂ)
    ((∑ τ : E →+* ℂ, ‖τ (algebraMap F E s)‖) * B)
  let f : GamG σ W.gram → Fin W.rank → Fin W.rank → E :=
    fun γ i j => s • (u γ : Matrix (Fin W.rank) (Fin W.rank) E) i j
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi (fun _ : Fin W.rank => Set.Finite.pi (fun _ : Fin W.rank => hS))).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro i j
    refine ⟨hint γ hγ i j, fun τ => ?_⟩
    show ‖τ (s • (u γ : Matrix (Fin W.rank) (Fin W.rank) E) i j)‖ ≤ _
    rw [Algebra.smul_def, map_mul, norm_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun τ : E →+* ℂ => ‖τ (algebraMap F E s)‖)
      (fun τ _ => norm_nonneg _) (Finset.mem_univ τ)) (hB _ (hu γ) τ i j) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · intro γ _ γ' _ h
    have hu' : (u γ : Matrix (Fin W.rank) (Fin W.rank) E) = u γ' := by
      ext i j
      exact smul_right_injective E hs0 (congrFun (congrFun h i) j)
    have h2 : HA.mat (AF F) σ W.gram (γ : HA (AF F) σ W.gram) =
        HA.mat (AF F) σ W.gram (γ' : HA (AF F) σ W.gram) := by
      rw [← hbc, ← hbc, Units.ext hu']
    exact Subtype.ext (Subtype.ext h2)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
