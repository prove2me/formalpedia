-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.level_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:15:21.303215+00:00
-- url     : https://prove2.me/submissions/a9b74345-f744-4382-b4ba-9ae0a8900f2d

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_df.hex_61.Thm_Formalism_MainNotions_Gaps_LevGap_comb_crd
import Theorems.hex_ff.hex_9d.Thm_Formalism_MainNotions_Gaps_LevGap_ringT
import Theorems.hex_8d.hex_6f.Thm_Formalism_MainNotions_Gaps_LevGap_t2T
import Theorems.hex_a2.hex_8a.Thm_Formalism_MainNotions_Gaps_LevGap_comb_cont
import Theorems.hex_43.hex_41.Thm_Formalism_MainNotions_Gaps_LevGap_comb_open
import Theorems.hex_80.hex_6c.Thm_Formalism_MainNotions_Gaps_LevGap_isClosed_UPts
import Theorems.hex_5f.hex_6b.Thm_Formalism_MainNotions_Gaps_LevGap_isCompact_GL_of
import Theorems.hex_1b.hex_fe.Thm_Formalism_MainNotions_Gaps_LevGap_entry_bd
import Theorems.hex_4c.hex_4e.Thm_Formalism_MainNotions_Gaps_LevGap_isOpen_intAd
import Theorems.hex_f1.hex_b2.Thm_Formalism_MainNotions_Gaps_LevGap_t2Space_adeleRing_numberField
import Theorems.hex_24.hex_f5.Thm_Formalism_MainNotions_Gaps_LevGap_isCompact_scaled
import Theorems.hex_08.hex_bd.Thm_Formalism_MainNotions_Gaps_LevGap_crd_prV
import Theorems.hex_9f.hex_e7.Thm_Formalism_MainNotions_Gaps_LevGap_hO_v
import Theorems.hex_1e.hex_1f.Thm_Formalism_MainNotions_Gaps_LevGap_exists_int_span
import Theorems.hex_5a.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_exists_den
import Theorems.hex_7e.hex_60.Thm_Formalism_MainNotions_Gaps_LevGap_bc_apply
import Theorems.hex_db.hex_78.Thm_Formalism_MainNotions_Gaps_LevGap_congAt_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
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
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT'
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix n n E) (Λ : Submodule (𝓞 E) (n → E))
    (N N' c : ℕ) (hN : N ≠ 0) (hN' : N' ≠ 0) (hc : c ≠ 0)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∀ i, (N' : E) * x i ∈ intOE E)
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL n (E ⊗[F] v.adicCompletion F)))
    (hlev : ∀ v, Uloc v ≤ levelVL σ J v Λ)
    (hcong : ∀ v : HeightOneSpectrum (𝓞 F), ∀ g ∈ UPts σ J (v.adicCompletion F), CongAt v c g → CongAt v c g⁻¹ → g ∈ Uloc v)
    (U : Subgroup (GL n (E ⊗[F] 𝔸)))
    (hU : ∀ x, x ∈ U ↔ x ∈ UPts σ J 𝔸 ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v) :
    IsCompact (U : Set (GL n (E ⊗[F] 𝔸))) ∧ IsOpen {x : UPts σ J 𝔸 | (x : GL n (E ⊗[F] 𝔸)) ∈ U} := by
  have iR : IsTopologicalRing (E ⊗[F] 𝔸) := ringT (F := F) (E := E) 𝔸
  have iA : T2Space 𝔸 := t2Space_adeleRing_numberField
  have iT : T2Space (E ⊗[F] 𝔸) := t2T (F := F) (E := E) 𝔸

  obtain ⟨e, he⟩ := exists_int_span (F := F) (E := E)
  set O1 : Set (E ⊗[F] 𝔸) :=
    comb 𝔸 (fun l => algebraMap (𝓞 E) E (e l)) '' (Set.pi Set.univ fun _ => (intAd F : Set 𝔸)) with hO1
  have hO1o : IsOpen O1 :=
    comb_open 𝔸 _ he _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_intAd)
  have hO10 : (0 : E ⊗[F] 𝔸) ∈ O1 := ⟨0, fun _ _ => zero_mem _, map_zero _⟩
  set ci : E ⊗[F] 𝔸 := algebraMap F (E ⊗[F] 𝔸) (c : F)⁻¹ with hci
  set W : Set (GL n (E ⊗[F] 𝔸)) := {g | ∀ i j,
    ci * ((g : Matrix n n (E ⊗[F] 𝔸)) i j - (1 : Matrix n n (E ⊗[F] 𝔸)) i j) ∈ O1 ∧
    ci * (((g⁻¹ : GL n (E ⊗[F] 𝔸)) : Matrix n n (E ⊗[F] 𝔸)) i j -
      (1 : Matrix n n (E ⊗[F] 𝔸)) i j) ∈ O1} with hW
  have hWo : IsOpen W := by
    rw [hW]
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
    · exact hO1o.preimage (continuous_const.mul
        ((Units.continuous_val.matrix_elem i j).sub continuous_const))
    · exact hO1o.preimage (continuous_const.mul
        ((Units.continuous_coe_inv.matrix_elem i j).sub continuous_const))
  have hW1 : (1 : GL n (E ⊗[F] 𝔸)) ∈ W := by
    intro i j
    simp only [inv_one, Units.val_one, sub_self, mul_zero]
    exact ⟨hO10, hO10⟩
  have hWU : ∀ g ∈ UPts σ J 𝔸, g ∈ W → g ∈ U := by
    intro g hg hgW
    refine (hU g).2 ⟨hg, fun v => hcong v _ (Formalism.UG.P.afsplit_bc_mem σ J v g hg) ?_ ?_⟩
    · exact congAt_of e c hc g (fun i j => (hgW i j).1) v
    · rw [← map_inv]
      exact congAt_of e c hc g⁻¹ (fun i j => (hgW i j).2) v
  have hopen : IsOpen ((U.subgroupOf (UPts σ J 𝔸) : Subgroup (UPts σ J 𝔸)) : Set (UPts σ J 𝔸)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine Filter.mem_of_superset ((hWo.preimage continuous_subtype_val).mem_nhds hW1) ?_
    intro x hx
    exact Subgroup.mem_subgroupOf.2 (hWU x x.2 hx)
  have hclosed : IsClosed (U : Set (GL n (E ⊗[F] 𝔸))) := by
    have hc1 := Subgroup.isClosed_of_isOpen _ hopen
    have hc2 := (isClosed_UPts 𝔸 σ J).isClosedEmbedding_subtypeVal.isClosedMap _ hc1
    convert hc2 using 1
    ext g
    constructor
    · intro hg
      exact ⟨⟨g, ((hU g).1 hg).1⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.1 hx
  refine ⟨?_, hopen⟩

  set b := Module.finBasis F E
  set β := Module.finBasis ℤ (𝓞 E)
  obtain ⟨N1, hN10, hN1⟩ := exists_den b (fun j => β j)
  set c' : F := N1 * N' * N with hc'
  have hc'0 : c' ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN10 (Nat.cast_ne_zero.2 hN')) (Nat.cast_ne_zero.2 hN)
  set C : Set (E ⊗[F] 𝔸) :=
    comb 𝔸 b '' (Set.pi Set.univ fun _ => {a : 𝔸 | algebraMap F 𝔸 c' * a ∈ intAd F}) with hC
  have hCc : IsCompact C :=
    (isCompact_univ_pi fun _ => isCompact_scaled c' hc'0).image (comb_cont 𝔸 _)
  have hent : ∀ g ∈ U, ∀ i j, (g : Matrix n n (E ⊗[F] 𝔸)) i j ∈ C := by
    intro g hg i j
    refine ⟨fun l => crd 𝔸 b l ((g : Matrix n n (E ⊗[F] 𝔸)) i j), fun l _ v => ?_, comb_crd 𝔸 b _⟩
    have hs := (Subgroup.mem_inf.1 (hlev v (((hU g).1 hg).2 v))).2
    have := entry_bd (v.adicCompletionIntegers F).toSubring (hO_v v) b (fun j => β j)
      β.span_eq N1 hN1 Λ N N' h1 h2 _ hs i j l
    rw [bc_apply, crd_prV] at this
    exact this
  refine (isCompact_GL_of C hCc).of_isClosed_subset hclosed ?_
  intro g hg i j
  exact ⟨hent g hg i j, hent g⁻¹ (inv_mem hg) i j⟩
end Formalism.MainNotions.Gaps.LevGap
