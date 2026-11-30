-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.latDetH_pseudo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:21.214176+00:00
-- url     : https://prove2.me/submissions/6420b38e-4775-4b92-a219-6013b07a8cf3

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Theorems.hex_90.hex_98.Thm_GlobalTheory_LoopC_FrameDet_relIndex_pi_pi
import Theorems.hex_67.hex_24.Thm_GlobalTheory_LoopC_FrameDet_idxN_one_mul_absNorm
import Theorems.hex_9b.hex_e6.Thm_GlobalTheory_LoopC_FrameDet_isLattice_pi
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_bb.Thm_GlobalTheory_DegCnt_FixDisc_idx_gmap
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_DegCnt_FixDisc_main
import Theorems.hex_87.hex_28.Thm_GlobalTheory_Mass_DetAgree_genIdxH_eq_idxN
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_18.hex_95.Thm_GlobalTheory_Mass_DiscOrder_idxN_eq_one
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_Mass_RowPerp_swap_zero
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι]
variable [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution [DecidableEq ι] (hK : IsCMUnram K) (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (v : ι → V)
    (hG : (Matrix.of fun i j => h (v i) (v j)).det ≠ 0)
    (I : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI : ∀ i, 1 ≤ I i)
    (hint : IsIntegralLat h (pseudo v I)) :
    latDetH h (pseudo v I) ^ 2 = ((|Algebra.norm ℚ (Matrix.of fun i j => h (v i) (v j)).det| *
      (∏ i, FractionalIdeal.absNorm (I i)) ^ 2 : ℚ) : ℝ) := by
  set G : Matrix ι ι K := Matrix.of fun i j => h (v i) (v j) with hGd
  set φ := Fintype.linearCombination K v with hφ
  let h' : (ι → K) →ₗ⋆[K] (ι → K) →ₗ[K] K := (h.comp φ).compl₂ φ
  have hh : ∀ x y, h' x y = h (φ x) (φ y) := fun _ _ => rfl
  have hx : ∀ y x, h' y x = ∑ i, star (y i) * (G *ᵥ x) i := fun y x => by
    simp only [hh, hφ, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, RingHom.id_apply, mulVec, dotProduct, hGd,
      Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hx1 : ∀ i x, h' (Pi.single i 1) x = (G *ᵥ x) i := fun i x => by
    rw [hx, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
  have hs' : h'.IsSymm := ⟨fun x y => hs.eq _ _⟩
  have hr : ∀ x, (∀ y, h' y x = 0) → x = 0 := fun x H =>
    Matrix.eq_zero_of_mulVec_eq_zero hG (funext fun i => by rw [← hx1, H]; rfl)
  have hn' : h'.Nondegenerate := ⟨fun x H => hr x fun y => RowPerp.swap_zero hs' (H y), hr⟩
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x H => hr x fun y => by rw [hh, H, map_zero]
  set P := Submodule.pi Set.univ fun i => (I i : Submodule (𝓞 K) K) with hP
  set P₀ := Submodule.pi Set.univ fun _ : ι =>
    ((1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) with hP₀
  have hPl : Submodule.IsLattice K P := isLattice_pi I hI
  have hP₀l : Submodule.IsLattice K P₀ := isLattice_pi _ fun _ => le_rfl
  have hle : P₀ ≤ P := fun x H i hi => hI i (H i hi)
  have hPi : IsIntLat h' P := ⟨hPl, fun x a y b => hint _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩⟩
  have hP₀i : IsIntLat h' P₀ := ⟨hP₀l, fun x a y b => hPi.2 x (hle a) y (hle b)⟩
  have e1 := ((DiscOrder.main K _ h' hK hs' hn' P₀ hP₀i).2.2.1 P hPi hle).2
  have n0 := (DiscOrder.main K _ h' hK hs' hn' P hPi).1
  have e2 : idxN P P₀ = ∏ i, idxN (I i : Submodule (𝓞 K) K) 1 := by
    rw [← FractionalIdeal.coe_one (S := nonZeroDivisors (𝓞 K))]
    exact relIndex_pi_pi
      (fun _ => ((1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K).toAddSubgroup)
      fun i => (I i : Submodule (𝓞 K) K).toAddSubgroup
  have e3 : (discN h' P₀ : ℚ) = |Algebra.norm ℚ G.det| := by
    have hd : LinearMap.det (Matrix.toLin' G) ≠ 0 := by rwa [LinearMap.det_toLin']
    have hm : ∀ x, x ∈ dual h' P₀ ↔ G *ᵥ x ∈ P₀ := fun x => by
      rw [dualBasic_mem_dual]
      refine ⟨fun H i _ => ?_, fun H y hy => ?_⟩
      · rw [FractionalIdeal.coe_one, ← hx1]
        refine H _ fun j _ => ?_
        rw [Pi.single_apply]
        split_ifs
        · exact FractionalIdeal.one_mem_one _
        · exact zero_mem _
      · rw [hx]
        refine Submodule.sum_mem _ fun i _ => ?_
        obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 (hy i (Set.mem_univ i))
        obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (H i (Set.mem_univ i))
        obtain ⟨t, ht⟩ := star_algebraMap_ringOfIntegers_mem_range a
        exact Submodule.mem_one.2 ⟨t * b, by rw [map_mul, ht, ha, hb]⟩
    have hg : gmap ((Matrix.toLin' G).equivOfDetNeZero hd) (dual h' P₀) = P₀ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hm y).1 hy
      · intro H
        obtain ⟨y, rfl⟩ := ((Matrix.toLin' G).equivOfDetNeZero hd).surjective x
        exact ⟨y, (hm y).2 H, rfl⟩
    have hl := (dualLattice (𝓞 K) K _ h' hs' hn' star_algebraMap_ringOfIntegers_mem_range P₀ hP₀l).1
    have := GlobalTheory.DegCnt.FixDisc.idx_gmap hl hl _ le_rfl (hg.le.trans fun x a =>
      (dualBasic_mem_dual _ _ _).2 fun y b => hP₀i.2 y b x a)
    rw [hg, idxN_eq_one.2 le_rfl] at this
    rw [discN, this, ← LinearMap.det_toLin' G]
    simp
  have e4 : idxN (dualInH h (pseudo v I)) (pseudo v I) = discN h' P := by
    have a : (pseudo v I).toAddSubgroup = P.toAddSubgroup.map φ.toAddMonoidHom := rfl
    have c : Submodule.span K (pseudo v I : Set V) = LinearMap.range φ := by
      change Submodule.span K (φ '' P) = _
      rw [← Submodule.map_span, hPl.span_eq_top, Submodule.map_top]
    have b : (dualInH h (pseudo v I)).toAddSubgroup = (dual h' P).toAddSubgroup.map φ.toAddMonoidHom := by
      rw [dualInH, c]
      ext x
      constructor
      · rintro ⟨h1, y, rfl⟩
        exact ⟨y, (dualBasic_mem_dual _ _ _).2 fun z hz => (dualBasic_mem_dual _ _ _).1 h1 _ ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(dualBasic_mem_dual _ _ _).2 ?_, y, rfl⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (dualBasic_mem_dual _ _ _).1 hy z hz
    rw [idxN, a, b, AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
    rfl
  have hd : pseudo v I ≤ dualInH h (pseudo v I) := fun x a =>
    ⟨(dualBasic_mem_dual _ _ _).2 fun y b => hint y b x a, Submodule.subset_span a⟩
  rw [latDetH, DetAgree.genIdxH_eq_idxN hd (e4 ▸ n0), Real.sq_sqrt (Nat.cast_nonneg _), e4, ← e3, e1, e2]
  have e5 : ((∏ i, idxN (I i : Submodule (𝓞 K) K) 1 : ℕ) : ℚ) * ∏ i, FractionalIdeal.absNorm (I i) = 1 := by
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => idxN_one_mul_absNorm _ (hI i)
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow, e5]
  simp
end GlobalTheory.LoopC.FrameDet
