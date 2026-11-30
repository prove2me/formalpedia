-- Prove2me | solution 1 for GlobalTheory.LoopC.FixedLift.tuples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:43:56.458138+00:00
-- url     : https://prove2.me/submissions/e576b02f-c104-4c47-9195-0c23b57cd377

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
import Theorems.hex_81.hex_f7.Thm_P2M_GlobalTheory_LoopC_FixedLift_mem_dual__fa91c682cb52
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_25.hex_ab.Thm_GlobalTheory_DefinitePacking_dualPack
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f2.hex_bd.Thm_GlobalTheory_exists_reps_cofVec_orth_mod_rowSpace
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FixedLift
namespace GlobalTheory.LoopC.FixedLift
theorem _root_.solution (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ)) (S0 : Submodule (𝓞 K) V) (I : Ideal (𝓞 K)) (r s : ℕ)
    (Y : Matrix (Fin r) (Fin (r + 1)) (𝓞 K)) (b₀ : Fin (r + 1)) (T : ℕ) (G : K) (M Q : ℝ)
    (hs : h.IsSymm) (hτ : ∀ v a, τ v (star a) = starRingEnd ℂ (τ v a))
    (hN : ∀ a : K, ∏ v, ‖τ v a‖ ^ 2 = |((Algebra.norm ℚ a : ℚ) : ℝ)|)
    (hpos : ∀ v, ∀ x : V, x ≠ 0 → 0 < (τ v (h x x)).re) (hι : Nonempty ι)
    (hfg : S0.FG) (hint : Formalism.HermitianLatticesTheory.IsIntegralLat h S0)
    (hrk : finrank K (Submodule.span K (S0 : Set V)) = s) (hI : I ≠ ⊥)
    (hIS : I • dualInH h S0 ≤ S0) (hd : (Y.submatrix id b₀.succAbove).det ≠ 0)
    (hdQ : (Ideal.absNorm (Ideal.span {(Y.submatrix id b₀.succAbove).det}) : ℝ) ≤ Q)
    (hIM : (Ideal.absNorm I : ℝ) ≤ M) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hG : G ≠ 0)
    (hGQ : ∏ v, ‖τ v G‖ ≤ Q) :
    ∃ reps : Finset (Fin (r + 1) → V),
      (reps.card : ℝ) ≤ 9 ^ (s * Fintype.card ι) * (M * Q) ^ (s + s * r) ∧
      ∀ w : Fin (r + 1) → V, (∀ b, w b ∈ dualInH h S0) →
        (T : K) * h (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b) (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b) = G →
        ∃ w₀ ∈ reps, ∃ v : Fin r → V, (∀ a, v a ∈ S0) ∧ ∀ b, w b = w₀ b + ∑ a, Y a b • v a := by
  have hsp : Submodule.span K (dualInH h S0 : Set V) = Submodule.span K (S0 : Set V) := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun x hx => hx.2
    · exact Submodule.span_mono fun x hx =>
        ⟨mem_dual'.2 fun y hy => hint y hy x hx, Submodule.subset_span hx⟩
  obtain ⟨hfin, hcard⟩ := GlobalTheory.DefinitePacking.dualPack K V h ι τ (dualInH h S0) I s (fun v => ‖τ v G‖)
    hs hτ hN hpos hι (by rw [hsp, hrk]) hI
    (fun x hx y hy => Submodule.mem_one.1 (hint x (hIS hx) y (hIS hy)))
    (fun v => norm_pos_iff.2 (by simpa using hG))
  obtain ⟨R2, hR2, hcov⟩ := GlobalTheory.exists_reps_cofVec_orth_mod_rowSpace K V S0 (dualInH h S0) I r s Y b₀
    hfg hrk hI hIS hd
  let P : V → (Fin (r + 1) → V) → Prop := fun y w =>
    (∀ b, w b ∈ dualInH h S0) ∧ ∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b = y
  let w1 : V → Fin (r + 1) → V := fun y => Classical.epsilon (P y)
  refine ⟨(hfin.toFinset ×ˢ R2).image fun p => w1 p.1 + p.2, ?_, ?_⟩
  · have h1 : ((hfin.toFinset ×ˢ R2).image fun p => w1 p.1 + p.2).card ≤ hfin.toFinset.card * R2.card := by
      rw [← Finset.card_product]; exact Finset.card_image_le
    have h2 : (hfin.toFinset.card : ℝ) ≤ 9 ^ (s * Fintype.card ι) * (M * Q) ^ s := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      refine hcard.trans ?_
      gcongr
      refine max_le (one_le_mul_of_one_le_of_one_le hM hQ) ?_
      gcongr
    have h3 : (R2.card : ℝ) ≤ (M * Q) ^ (s * r) := by
      refine (Nat.cast_le.2 hR2).trans ?_
      rw [map_mul, mul_comm]
      push_cast
      gcongr
    calc _ ≤ (hfin.toFinset.card : ℝ) * R2.card := by exact_mod_cast h1
      _ ≤ (9 ^ (s * Fintype.card ι) * (M * Q) ^ s) * (M * Q) ^ (s * r) := by gcongr
      _ = _ := by rw [pow_add, mul_assoc]
  · intro w hw hG'
    set y := ∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b with hy
    have hP : P y (w1 y) := Classical.epsilon_spec ⟨w, hw, rfl⟩
    have hyA : y ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hw b), fun v => ?_⟩
      refine (Complex.re_le_norm _).trans ?_
      rw [← hG', map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hT)
    obtain ⟨u₀, hu₀, v, hv, e⟩ := hcov (w - w1 y) (fun b => Submodule.sub_mem _ (hw b) (hP.1 b))
      (by simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hP.2, ← hy, sub_self])
    refine ⟨w1 y + u₀, Finset.mem_image.2 ⟨(y, u₀), Finset.mem_product.2 ⟨hyA, hu₀⟩, rfl⟩, v, hv,
      fun b => ?_⟩
    have := e b
    simp only [Pi.sub_apply] at this
    rw [Pi.add_apply, add_assoc, ← this]; abel
end GlobalTheory.LoopC.FixedLift
