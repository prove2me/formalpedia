-- Prove2me | solution 1 for GlobalTheory.LoopC.FixedLift.card_frames_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:33.809364+00:00
-- url     : https://prove2.me/submissions/ae234220-24af-4f2a-9e5b-157b5f89afdd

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
import Theorems.hex_7a.hex_cc.Thm_GlobalTheory_LoopC_FixedLift_frame_move
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_LoopC_FixedLift_frame_castSucc
import Theorems.hex_cc.hex_fb.Thm_GlobalTheory_LoopC_FixedLift_frame_last
import Theorems.hex_c4.hex_fa.Thm_GlobalTheory_LoopC_FixedLift_cls_move
import Theorems.hex_33.hex_fb.Thm_GlobalTheory_LoopC_FixedLift_uni_int
import Theorems.hex_59.hex_d7.Thm_GlobalTheory_LoopC_FixedLift_tuples
import Theorems.hex_76.hex_41.Thm_GlobalTheory_LoopC_FixedLift_absNorm_span
import Theorems.hex_1f.hex_e0.Thm_GlobalTheory_LoopC_FixedLift_cofVec_map
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_LoopC_FixedLift_ddI_norm
import Theorems.hex_9f.hex_5c.Thm_GlobalTheory_LoopC_FixedLift_ddI_ne
import Theorems.hex_63.hex_33.Thm_GlobalTheory_LoopC_FixedLift_mul_mem_of
import Theorems.hex_20.hex_1c.Thm_GlobalTheory_LoopC_FixedLift_e_mem
import Theorems.hex_dd.hex_79.Thm_GlobalTheory_LoopC_FixedLift_move_mem
import Theorems.hex_14.hex_b8.Thm_GlobalTheory_LoopC_FixedLift_eich
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_cb.hex_89.Thm_GlobalTheory_LoopC_Centre_centralMap_mem_integralUnipotentFixingFrame
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_LoopC_PerpDisc_key
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_af.hex_d8.Thm_GlobalTheory_T_fixed_frames_perpendicular_vectors
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_T_frames_same_gram_differ_by_skew_solution
import Theorems.hex_9e.hex_c9.Thm_GlobalTheory_T_perpendicular_rank_ideal_bound
import Theorems.hex_5d.hex_44.Thm_GlobalTheory_T_standardBaseFlag_complement_integralLattice
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_xClasses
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
variable {D : D7}
namespace GlobalTheory.LoopC.FixedLift
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → IsSplit D F0 Λ → ∀ (P : LatW D) (φ : P →ₗ[𝓞 D.host.E] (hS D).V) (Z : GramM D) (s : ℕ) (De Q : ℝ), 1 ≤ s → s ≤ D.R.k → (∀ p, φ p ∈ XLam Λ (lf D F0)) → SubOK D (L0X D Λ (lf D F0)) P s De → QOK D u u' Z Q → (cntCl (FixSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P φ) (TEqv D Λ (lf D F0)) : ℝ≥0∞) ≤ ENNReal.ofReal (fixB D s (NT D u) De Q) := by
  intro D u u' F0 Λ hSt hb hΛ hsp P φ Z s De Q _ hsk hφ hsub hQ
  set X := FixSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P φ with hX
  rcases X.eq_empty_or_nonempty with hE | ⟨F1, hF1⟩
  · simp [cntCl, hE]
  obtain ⟨hcard, -, hf, -, hrd, hstar, hnorm, -⟩ := GlobalTheory.real_places_facts D
  obtain ⟨-, -, hpos, hlat, hint, -⟩ := GlobalTheory.T.standardBaseFlag_complement_integralLattice D u u' F0 Λ hSt hb hΛ
  obtain ⟨hrk, I, hI, hIN, hIS⟩ := GlobalTheory.T.perpendicular_rank_ideal_bound D u u' F0 Λ hSt hb hΛ P s De hsk hsub
  obtain ⟨hQ1, hQrd, ⟨b₀, hd, hdQ⟩, hG, hGQ⟩ := hQ
  have huni : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ := hΛ.2.1.2.1
  have hZ : ∀ F' ∈ X, ∀ a b, (hS D).hT (F0.e a) (frame F' b) = Z (Fin.castSucc a) b := by
    intro F' hF' a b
    rw [← hF'.2.2.1, ← frame_castSucc (lf D F0) a]
    rfl
  have hfr : ∀ b, frame F1 b ∈ Λ := fun b => by
    refine Fin.lastCases ?_ (fun c => ?_) b
    · rw [frame_last]; exact hF1.1.1
    · rw [frame_castSucc]; exact hF1.2.1 c
  choose Y hY using fun a b => uni_int huni (e_mem D F0 hΛ a).1 (hfr b)
  let Y' : Matrix (Fin D.R.rS) (Fin (D.R.rS + 1)) (𝓞 D.host.E) := Y
  have hYZ : Y'.map (algebraMap (𝓞 D.host.E) D.host.E) = Z.submatrix Fin.castSucc id := by
    funext a b
    exact (hY a b).trans (hZ F1 hF1 a b)
  have hdet : algebraMap (𝓞 D.host.E) D.host.E (Y'.submatrix id b₀.succAbove).det = rowMinor D Z b₀ := by
    rw [rowMinor, ← hYZ, RingHom.map_det]
    rfl
  have hd' : (Y'.submatrix id b₀.succAbove).det ≠ 0 := fun h => hd (by rw [← hdet, h, map_zero])
  have hdQ' : (Ideal.absNorm (Ideal.span {(Y'.submatrix id b₀.succAbove).det}) : ℝ) ≤ Q := by
    rw [absNorm_span, ← hnorm]
    rw [← hdet] at hdQ
    exact hdQ
  have hT : 1 ≤ Tu D u := hSt.2.1.one_le
  have hNT : 1 ≤ NT D u := one_le_pow₀ (by exact_mod_cast hT)
  have hDe : 1 ≤ De := le_trans (by exact_mod_cast hsub.2.2.1) hsub.2.2.2.1
  have hne : Nonempty D.what₂.Tau := by
    rw [← Fintype.card_pos_iff, hcard, ← hf]
    exact finrank_pos
  set S0 := perpW D (L0X D Λ (lf D F0)) P with hS0
  have hle : S0 ≤ L0X D Λ (lf D F0) := inf_le_left
  obtain ⟨RW, hRW, hcovW⟩ := tuples D.host.E (D.sp.X 0).V (D.sp.X 0).hT D.what₂.Tau (embS D) S0 I D.R.rS s
    Y' b₀ (Tu D u) _ (De ^ 2 * NT D u ^ 2) Q (D.sp.X 0).herm hstar hnorm
    (fun v => hpos (embS D v)) hne (hlat.fg.of_le hle)
    (fun x hx y hy => hint x (hle hx) y (hle hy)) hrk hI hIS hd' hdQ' hIN
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hDe) (one_le_pow₀ hNT)) hQ1 hT hG hGQ
  obtain ⟨RX, hRX, hcovX⟩ := GlobalTheory.xClasses D.host.E (ddI D ^ D.R.rS) D.R.rS Y' b₀
    (pow_ne_zero _ (ddI_ne D)) hd'
  have hRX' : (RX.card : ℝ) ≤ Q ^ (2 * D.R.rS ^ 2) := by
    refine (Nat.cast_le.2 hRX).trans ?_
    rw [map_mul, map_pow, pow_mul, pow_two Q]
    push_cast
    rw [ddI_norm, ← pow_mul]
    gcongr
  let Pw : (Fin (D.R.rS + 1) → (D.sp.X 0).V) → Fg D ((Tu D u' : ℕ) : D.host.E) → Prop := fun w F' =>
    F' ∈ X ∧ ∀ b, IsWcomp D P (frame F' b) (w b)
  haveI : Nonempty (Fg D ((Tu D u' : ℕ) : D.host.E)) := ⟨F1⟩
  let G : (Fin (D.R.rS + 1) → (D.sp.X 0).V) → Fg D ((Tu D u' : ℕ) : D.host.E) := fun w =>
    Classical.epsilon (Pw w)
  let g : (Fin (D.R.rS + 1) → (D.sp.X 0).V) × Matrix (Fin D.R.rS) (Fin (D.R.rS + 1)) D.host.E →
      Set (Fg D ((Tu D u' : ℕ) : D.host.E)) := fun p =>
    cls Λ (lf D F0) X fun b => frame (G p.1) b + ∑ a, p.2 a b • F0.e a
  have key : {O : Set (Fg D ((Tu D u' : ℕ) : D.host.E)) |
      ∃ a ∈ X, O = {b | b ∈ X ∧ TEqv D Λ (lf D F0) a b}} ⊆ ((RW ×ˢ RX).image g : Finset _) := by
    rintro _ ⟨F', hF', rfl⟩
    change cls Λ (lf D F0) X (frame F') ∈ _
    obtain ⟨w, hw, hwG⟩ := GlobalTheory.T.fixed_frames_perpendicular_vectors D u u' F0 Λ hSt hb hΛ hsp P φ Z hφ hsub.1 F' hF'
    obtain ⟨w₀, hw₀, v, hv, ew⟩ := hcovW w (fun b => (hw b).2) (by
      rw [← hwG, ← hYZ]
      simp only [cofVec_map, algebraMap_smul])
    obtain ⟨n, hn, sn⟩ := eich hb hΛ hφ (-v) fun a => S0.neg_mem (hv a)
    have hF2 : move n hn.1.1.1 F' ∈ X := move_mem hn hF'
    have hP2 : Pw w₀ (move n hn.1.1.1 F') := by
      refine ⟨hF2, fun b => ?_⟩
      have e0 : w₀ b = w b - ∑ a, Y' a b • v a := eq_sub_of_add_eq (ew b).symm
      refine ⟨?_, fun σ hσ => ?_⟩
      · rw [e0]
        refine Submodule.sub_mem _ (hw b).1.1 (Submodule.sum_mem _ fun a _ => ?_)
        exact (S0.smul_mem (Y' a b) (hv a)).2
      · rw [frame_move, sn, (hw b).1.2 σ hσ, e0, map_sub, map_sum, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have : (hS D).hT ((lf D F0).fl.e a) (frame F' b) = algebraMap _ D.host.E (Y' a b) :=
          (hZ F' hF' a b).trans (congrFun (congrFun hYZ a) b).symm
        rw [this, ← algebraMap_smul D.host.E (Y' a b) (v a), map_smul, Pi.neg_apply, map_neg,
          smul_eq_mul, mul_neg]
    have hPG : Pw w₀ (G w₀) := Classical.epsilon_spec ⟨_, hP2⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := GlobalTheory.T.frames_same_gram_differ_by_skew_solution D u u' F0 Λ hSt hb hΛ P φ Z hφ (G w₀) hPG.1 _ hF2
      fun b => ⟨w₀ b, hPG.2 b, hP2.2 b⟩
    obtain ⟨x₀, hx₀, c, hc, ex⟩ := hcovX x (fun a b α hα => mul_mem_of D _ (hx2 a b) hα)
      (by rw [hYZ]; exact hx3)
    obtain ⟨m, hm, -, hmf⟩ := GlobalTheory.LoopC.Centre.centralMap_mem_integralUnipotentFixingFrame D _ (lf D F0) Λ huni (fun a => (e_mem D F0 hΛ a).1) c hc
    have hne : ∀ a, n (F0.e a) = F0.e a := fun a => by
      have := hn.2.1 a.castSucc
      rwa [frame_castSucc] at this
    have hme : ∀ a, m (F0.e a) = F0.e a := fun a => by
      have := hm.2 a.castSucc
      rwa [frame_castSucc] at this
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(w₀, x₀), Finset.mem_product.2 ⟨hw₀, hx₀⟩, ?_⟩)
    rw [← cls_move (F := lf D F0) X (frame F') hn.1 hne]
    refine (cls_move (F := lf D F0) X _ hm.1 hme).symm.trans ?_
    congr 1
    funext b
    rw [← frame_move n hn.1.1.1, hx1, hmf, ex, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.add_apply, add_smul, Matrix.mul_apply, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    have : (hS D).hT ((lf D F0).fl.e a') (frame (G w₀) b + ∑ a, x₀ a b • F0.e a) =
        (Y'.map (algebraMap (𝓞 D.host.E) D.host.E)) a' b := by
      rw [hYZ, map_add, map_sum]
      have : ∀ a, (hS D).hT ((lf D F0).fl.e a') (x₀ a b • F0.e a) = 0 := fun a => by
        rw [map_smul, show (hS D).hT ((lf D F0).fl.e a') (F0.e a) = 0 from F0.e_iso a' a, smul_zero]
      simp only [this, Finset.sum_const_zero, add_zero]
      exact hZ _ hPG.1 a' b
    rw [this]
    rfl
  have h1 : cntCl X (TEqv D Λ (lf D F0)) ≤ ((RW.card * RX.card : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard key).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← Finset.card_product]
    exact_mod_cast Finset.card_image_le
  refine (ENat.toENNReal_le.2 h1).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [fixB, ← hcard]
  push_cast
  gcongr
end GlobalTheory.LoopC.FixedLift
