-- Prove2me | solution 1 for GlobalTheory.T.flagClass_measure_bound_lattice_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:35.258181+00:00
-- url     : https://prove2.me/submissions/686c5714-86fa-458a-822d-063764438579

import Mathlib
import Definitions.hex_00.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliser
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_0d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliserStatement
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_df.hex_b0.Thm_GlobalTheory_FlagBase_OneClass_covol_le
import Theorems.hex_63.hex_00.Thm_GlobalTheory_FlagBase_OneClass_gauge_pos
import Theorems.hex_84.hex_94.Thm_GlobalTheory_FlagBase_OneClass_layerProd_nonneg
import Theorems.hex_8b.hex_73.Thm_GlobalTheory_FlagBase_OneClass_layerProd_pos
import Theorems.hex_1b.hex_59.Thm_GlobalTheory_FlagBase_OneClass_locSize_nonneg
import Theorems.hex_21.hex_7a.Thm_GlobalTheory_FlagBase_OneClass_measurable_layerProd
import Theorems.hex_11.hex_22.Thm_GlobalTheory_FlagBase_OneClass_pi_compl
import Theorems.hex_2b.hex_e0.Thm_GlobalTheory_FlagBase_OneClass_size_nonneg
import Theorems.hex_56.hex_3c.Thm_GlobalTheory_FlagMeas_LeviCompact_compactSpace_allPos
import Theorems.hex_b2.hex_5c.Thm_GlobalTheory_FlagMeas_LeviCompact_continuous_hs_uMat
import Theorems.hex_af.hex_39.Thm_GlobalTheory_FlagMeas_LeviCompact_exists_eq_mul_preimage
import Theorems.hex_66.hex_6e.Thm_GlobalTheory_FlagMeas_LeviCompact_exists_frame
import Theorems.hex_ca.hex_72.Thm_GlobalTheory_FlagMeas_SatModel_cIw_pos
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_GaugeConst_gauge_exists_pos_unique
import Theorems.hex_60.hex_47.Thm_GlobalTheory_GaugeProd_Asym_prod
import Theorems.hex_0a.hex_74.Thm_GlobalTheory_GaussMean_Sphere_gaussDens_sphere
import Theorems.hex_84.hex_32.Thm_GlobalTheory_IwConst_IsCut_isON
import Theorems.hex_4d.hex_12.Thm_GlobalTheory_IwConst_IsCut_subgroup
import Theorems.hex_9f.hex_9c.Thm_GlobalTheory_IwConst_ballVol_ne_top
import Theorems.hex_48.hex_e0.Thm_GlobalTheory_IwConst_ballVol_ne_zero
import Theorems.hex_25.hex_c0.Thm_GlobalTheory_IwConst_isCompact_hsBall
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_IwConst_measurableSet_hsBall
import Theorems.hex_93.hex_81.Thm_GlobalTheory_IwConst_measurableSet_slab
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_IwConst_tendsto_mul_balls
import Theorems.hex_99.hex_7b.Thm_GlobalTheory_IwConst_triple_const
import Theorems.hex_12.hex_77.Thm_GlobalTheory_IwConst_triple_mono
import Theorems.hex_39.hex_c2.Thm_GlobalTheory_PointEquivariance_frm_det
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_52.hex_e2.Thm_GlobalTheory_RadCov_adj_frame
import Theorems.hex_a0.hex_7f.Thm_GlobalTheory_RadCov_covol_mono_left
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_RadCov_exists_deg
import Theorems.hex_c9.hex_4f.Thm_GlobalTheory_RadCov_layer_covolume
import Theorems.hex_4d.hex_80.Thm_GlobalTheory_RadCov_lowers_adj
import Theorems.hex_31.hex_af.Thm_GlobalTheory_RadCov_lowers_anti
import Theorems.hex_4f.hex_c2.Thm_GlobalTheory_RadCov_lowers_eq_bot
import Theorems.hex_9d.hex_96.Thm_GlobalTheory_RadCov_lowers_mul_zero
import Theorems.hex_41.hex_17.Thm_GlobalTheory_RadCov_lowers_succ_le
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_RadCov_real_domain
import Theorems.hex_a0.hex_b8.Thm_GlobalTheory_StabRing_cT_add_rect
import Theorems.hex_0e.hex_8f.Thm_GlobalTheory_StabUnfold_exists_dual_of_anisotropic_orthogonal
import Theorems.hex_91.hex_18.Thm_GlobalTheory_StabUnfold_realUJ_eq
import Theorems.hex_cc.hex_a3.Thm_GlobalTheory_StabUnfold_star_dot_Jm
import Theorems.hex_de.hex_c6.Thm_GlobalTheory_T_adjoint_mem_and_exists_integral_point
import Theorems.hex_88.hex_e2.Thm_GlobalTheory_T_autInst_degree_rootDiscriminant_rank
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_T_complexFlagAtEmbeddingFrame_finrank_and_lowers
import Theorems.hex_50.hex_f0.Thm_GlobalTheory_T_covolume_le_prod_layers_unipotent
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_T_embeddingsMatchInfinitePlaces_autInstance
import Theorems.hex_97.hex_43.Thm_GlobalTheory_T_exists_algebra_isotropicFlagSelfAdjointLevi
import Theorems.hex_f8.hex_0c.Thm_GlobalTheory_T_exists_algebras_maxCompact_and_levi_inter
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_T_exists_biorthogonal_frame_of_saturated_flag
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_T_exists_blockDiag_unitary_product_hom
import Theorems.hex_f2.hex_9b.Thm_GlobalTheory_T_exists_gauge_measures_isotropicFlag_parabolic
import Theorems.hex_ea.hex_da.Thm_GlobalTheory_T_exists_integral_points_algebra_subgroup
import Theorems.hex_81.hex_4e.Thm_GlobalTheory_T_exists_nilpotentAlgebra_isotropicFlagUnipotentRadical
import Theorems.hex_7c.hex_b9.Thm_GlobalTheory_T_exists_orthonormal_block_frame_of_complex_flag
import Theorems.hex_93.hex_d4.Thm_GlobalTheory_T_exists_riemannianHaar_unitaryJSubgroupOfAlgebra
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_T_exists_selfDual_flag_of_saturated_isotropic_flag
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_T_exists_skew_orthonormal_basis_adapted_filtration
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_T_exists_unitary_leading_term_of_skew_layer
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_T_finrank_matricesLoweringFiltrationBy_eq_succ_add
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_T_flagGradedPieceSizes_stabiliser_mul
import Theorems.hex_76.hex_0c.Thm_GlobalTheory_T_flagLatticeStabiliserRealGroup_mul_mem
import Theorems.hex_1d.hex_db.Thm_GlobalTheory_T_flagLayerProductMeasure_mul_prod_local
import Theorems.hex_0a.hex_da.Thm_GlobalTheory_T_gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics
import Theorems.hex_97.hex_6c.Thm_GlobalTheory_T_gauge_measure_quotient_unitaryJ_vector_stabiliser
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_T_gradedPieceSizes_unipotent_levi_compact_move
import Theorems.hex_10.hex_43.Thm_GlobalTheory_T_isRiemannianHaarOnSubgroup_map_mul_right_unitary
import Theorems.hex_32.hex_7a.Thm_GlobalTheory_T_isSaturatedIsotropicFlag_of_adaptedBasis
import Theorems.hex_7e.hex_5e.Thm_GlobalTheory_T_isTotallyIsotropicFlag_complexified_saturatedFlag
import Theorems.hex_89.hex_4c.Thm_GlobalTheory_T_isotropicFlagLevi_maxCompact_closed_subgroups
import Theorems.hex_28.hex_96.Thm_GlobalTheory_T_isotropicFlagUnipotentDim_eq_sum_pairs
import Theorems.hex_ae.hex_36.Thm_GlobalTheory_T_isotropicFlagUnipotentRadical_closed_subgroup_keeps
import Theorems.hex_7b.hex_c0.Thm_GlobalTheory_T_isotropicFlagUnipotentRadical_eq_lowering
import Theorems.hex_60.hex_ca.Thm_GlobalTheory_T_isotropicFlag_dimension_count
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_T_iwasawaGauge_definite_and_unitBody_volume
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_T_iwasawaNMKIntegration_pi_product
import Theorems.hex_76.hex_02.Thm_GlobalTheory_T_iwasawa_decomposition_unitary_isotropicFlag
import Theorems.hex_f4.hex_6c.Thm_GlobalTheory_T_iwasawa_integration_formula_up_to_constant
import Theorems.hex_44.hex_19.Thm_GlobalTheory_T_iwasawa_lieAlgebras_relative_position
import Theorems.hex_80.hex_8e.Thm_GlobalTheory_T_iwasawa_lintegral_unfold_compact_levi
import Theorems.hex_53.hex_c9.Thm_GlobalTheory_T_leviFactorInverseModulus_properties
import Theorems.hex_4a.hex_bd.Thm_GlobalTheory_T_levi_factor_integral_mod_integral_points_le
import Theorems.hex_93.hex_a9.Thm_GlobalTheory_T_localisedIwasawaIntegral_smallBall_asymptotics
import Theorems.hex_2c.hex_4b.Thm_GlobalTheory_T_measurable_flagLocalSizes_unitary
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_T_mem_maxCompact_inter_levi_iff_frame
import Theorems.hex_c6.hex_6c.Thm_GlobalTheory_T_prod_layer_height_quotients_eq_sq
import Theorems.hex_e7.hex_43.Thm_GlobalTheory_T_real_complex_span_orthonormal_skew_family
import Theorems.hex_90.hex_7c.Thm_GlobalTheory_T_riemannianHaarGauge_whole_group
import Theorems.hex_65.hex_24.Thm_GlobalTheory_T_right_invariant_eq_smul_left_invariant_probability
import Theorems.hex_1c.hex_a0.Thm_GlobalTheory_T_selfDualHermitianFlag_piece_heights
import Theorems.hex_db.hex_53.Thm_GlobalTheory_T_selfDual_hermitianFlag_at_complex_embedding
import Theorems.hex_14.hex_cd.Thm_GlobalTheory_T_smallBall_asymptotics_pi_weighted
import Theorems.hex_9b.hex_f6.Thm_GlobalTheory_T_tendsto_small_ball_density_of_squeeze
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_TraceOnto_exists_trace_one
import Theorems.hex_4f.hex_43.Thm_GlobalTheory_UnitaryVolume_Jm_allPos
import Theorems.hex_b5.hex_ed.Thm_GlobalTheory_UnitaryVolume_gauss_inv_single
import Theorems.hex_41.hex_92.Thm_GlobalTheory_UnitaryVolume_muG_univ_lt_top
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_UnitaryVolume_volU_pos
import Theorems.hex_21.hex_0a.Thm_GlobalTheory_UnitaryVolume_volU_succ
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_VolMaxK_blk_inj
import Theorems.hex_ed.hex_17.Thm_GlobalTheory_VolMaxK_continuous_emb
import Theorems.hex_28.hex_e9.Thm_GlobalTheory_VolMaxK_continuous_hs
import Theorems.hex_4c.hex_d0.Thm_GlobalTheory_VolMaxK_continuous_uMat
import Theorems.hex_79.hex_25.Thm_GlobalTheory_VolMaxK_exists_allPos
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_VolMaxK_exists_equiv
import Theorems.hex_16.hex_b7.Thm_GlobalTheory_VolMaxK_hs_blk
import Theorems.hex_49.hex_a1.Thm_GlobalTheory_VolMaxK_hs_nonneg
import Theorems.hex_33.hex_9f.Thm_GlobalTheory_VolMaxK_uMat_emb
import Theorems.hex_6d.hex_cb.Thm_GlobalTheory_VolMaxK_volU_pos
import Theorems.hex_e3.hex_0c.Thm_P2M_GlobalTheory_IwConst_volU_pos__675a209d53cb
import Theorems.hex_7d.hex_48.Thm_P2M_GlobalTheory_T_slab_measure_squeeze__b2e7daf7828d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
namespace GlobalTheory.RadCov
theorem radicalCovolume : RadicalCovolume := by
  classical
  intro I xf a j hj S hS ν _ hν
  obtain ⟨F, r, hF, hFm, hFS, hr, hrj, hra, hr0⟩ := GlobalTheory.T.exists_selfDual_flag_of_saturated_isotropic_flag I xf a j S hS
  obtain ⟨hτ, hha, hh1⟩ := GlobalTheory.T.selfDualHermitianFlag_piece_heights I xf a j hj S hS F hF hFm hFS
  obtain ⟨-, hfg, hsp, -, -⟩ := GlobalTheory.PointLattice.lamX_selfDual I (1, xf)
  obtain ⟨htc, hf1, hf2, -, -⟩ := GlobalTheory.Count.FrameMajorant.frames_give_majorants I (1, xf)
  obtain ⟨hadjL, helt⟩ := GlobalTheory.T.adjoint_mem_and_exists_integral_point I xf
  have hX := GlobalTheory.T.embeddingsMatchInfinitePlaces_autInstance I xf
  have hJ : I.Jᴴ = I.J := I.J_herm
  have hφ := fun v => I.cm.cmUnram.2.1 (I.φ v)
  set m := 2 * a + 1 with hm
  rw [← hFm] at hfg hsp hadjL helt
  set W : InfinitePlace I.F → ℕ → Submodule ℂ (Fin I.n → ℂ) := fun v => locFlag (I.φ v) (I.P v) F with hWdef
  have hW : ∀ v, IsDualFlag (Formalism.REAL.Jm (I.ε v)) (W v) m ∧ W v m = ⊤ := fun v => GlobalTheory.T.selfDual_hermitianFlag_at_complex_embedding I.E I.n m I.J (I.φ v) (I.P v) (I.ε v) F (hφ v) (I.P_unit v) (I.P_spec v) hF hsp
  have hWr := fun v => GlobalTheory.T.complexFlagAtEmbeddingFrame_finrank_and_lowers I.E I.n (I.φ v) (I.P v) F (I.P_unit v)
  have hN : ∀ v, flagN (I.ε v) (flagAt I S v) = {g | uMat g - 1 ∈ lowers (W v) 0} := fun v =>
    GlobalTheory.T.isotropicFlagUnipotentRadical_eq_lowering I.n a (I.ε v) (W v) _ (hW v).1 (hW v).2 fun i => by
      simp only [hWdef, locFlag, flagAt, hFS]
  choose U hU hUW using fun v => GlobalTheory.T.exists_orthonormal_block_frame_of_complex_flag I.n m (W v) r (hW v).1.1 (hW v).1.2.1
    (fun b hb => ((hW v).1.2.2.1 b hb).trans (hW v).2) (fun b => by
      rw [hWdef, (hWr v).1, (hWr v).1, hr])
  obtain ⟨deg, hdeg⟩ := exists_deg m (fun c => ∑ b ∈ Finset.range m, r b * r (b + c + 1))
    (fun c hc => Finset.sum_eq_zero fun b _ => by rw [hr0 (b + c + 1) (by omega), mul_zero])
    (dimN I.n j) (GlobalTheory.T.isotropicFlagUnipotentDim_eq_sum_pairs I.n a j r hrj hra hr0)
  have hbot : ∀ v, lowers (W v) m = ⊥ := fun v =>
    lowers_eq_bot (hW v).1.2.1 (hW v).1.2.2.1 (by rw [(hW v).2]; simp)
  have hadj : ∀ v c, ∀ X ∈ lowers (W v) c,
      Formalism.REAL.Jm (I.ε v) * Xᴴ * Formalism.REAL.Jm (I.ε v) ∈ lowers (W v) c := fun v c X hX =>
    lowers_adj (Formalism.REAL.Jm_conjTranspose _) (hW v).1 hX
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.one_mul])
      (fun y _ => by rw [(hW v).2]; trivial)
  choose B hB hBG hBs using fun v => GlobalTheory.T.exists_skew_orthonormal_basis_adapted_filtration I.n (dimN I.n j) m (I.ε v) (lowers (W v)) deg
    (lowers_succ_le (hW v).1.1) (hbot v) (hadj v) (fun c => by
      rw [hdeg, GlobalTheory.T.finrank_matricesLoweringFiltrationBy_eq_succ_add I.n m (W v) r (U v) (hU v) (hUW v) c])
  have hreal := fun v s => GlobalTheory.T.real_complex_span_orthonormal_skew_family I.n _ (I.ε v) (B v) s (hB v) (hBG v)
  have hle : ∀ b, F b ≤ F m := fun b => by
    rcases le_total b m with h | h
    · exact hF.1 h
    · exact (hF.2.2.1 b h).le
  obtain ⟨T, T', Λ, hT, hΛ, hFT⟩ := GlobalTheory.T.exists_biorthogonal_frame_of_saturated_flag I.E I.n m F r hF.1 hF.2.1 hF.2.2.1 ⟨hfg, hsp⟩
    (fun b y hy hyb => by
      by_cases hb : m ≤ b
      · rwa [hF.2.2.1 b hb]
      have e : b = m - (m - b) := by omega
      rw [e, hF.2.2.2 _ (by omega)]
      refine ⟨hy, fun x hx => ?_⟩
      clear hy
      induction hyb using Submodule.span_induction with
      | mem z hz => exact ((hF.2.2.2 (m - b) (by omega) z).1 (e ▸ hz)).2 x hx
      | zero => simp
      | add z z' _ _ h1 h2 => rw [Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
      | smul c z _ h1 => rw [Matrix.mulVec_smul, dotProduct_smul, h1, smul_zero]) hr
  have hkeep : ∀ c, ∀ Y ∈ lowers F c, ∀ y ∈ F m, Y *ᵥ y ∈ F m := fun c Y hY y hy =>
    hY m y (by rwa [hF.2.2.1 _ (by omega)])
  have hadjF : ∀ c, ∀ Y ∈ lowers F c, I.J⁻¹ * Yᴴ * I.J ∈ lowers F c := fun c Y hY =>
    lowers_adj hJ hF hY
      (by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ I.J_det.isUnit])
      (hadjL Y (hkeep c Y hY))
  obtain ⟨Γ, hΓ⟩ := GlobalTheory.T.exists_integral_points_algebra_subgroup I xf (fun v => lowers (W v) 0)
    (fun v X hX Y hY => lowers_succ_le (hW v).1.1 0 (lowers_mul_zero hX hY).1) (fun v => hadj v 0)
  have hΓ' : ∀ g, g ∈ Γ ↔ g ∈ latGroup I xf ∧ ∀ v, uMat (g v) - 1 ∈ lowers (W v) 0 := fun g => by
    rw [← SetLike.mem_coe, hΓ]; rfl
  obtain ⟨w, hw⟩ := GlobalTheory.TraceOnto.exists_trace_one I.E I.cm.cmUnram

  have hlayer : ∀ c : ℕ, ∃ D : Set (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℝ),
      MeasurableSet D ∧ (∀ x : InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℝ,
        ∃ γ ∈ Γ, (∀ v, uMat (γ v) - 1 ∈ (lowers (W v) c).restrictScalars ℝ) ∧
        (fun v (i : {i : Fin (dimN I.n j) // deg i = c}) =>
          (((uMat (γ v) - 1) * (B v i.1)ᴴ).trace).re + x v i) ∈ D) ∧
      volume D ≤ ENNReal.ofReal (Real.sqrt (2 ^ (I.f * ∑ b ∈ Finset.range m, r b * r (b + c + 1)) *
        ∏ b ∈ Finset.range m, Formalism.HermitianLatticesTheory.vInv I.E ^ (I.f * (r b * r (b + c + 1))) *
          (pieceHt (frm I (1, xf)) F b ^ r (b + c + 1) / pieceHt (frm I (1, xf)) F (b + c + 1) ^ r b))) := by
    intro c
    let crd : Matrix (Fin I.n) (Fin I.n) I.E →+
        (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℂ) :=
      { toFun := fun Y v i => ((I.P v)⁻¹ * Y.map (I.φ v) * I.P v * (B v i.1)ᴴ).trace
        map_zero' := by funext v i; simp
        map_add' := fun Y Y' => by
          funext v i
          simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul] }
    have c0 : ∀ Y v i, crd Y v i = ((I.P v)⁻¹ * Y.map (I.φ v) * I.P v * (B v i.1)ᴴ).trace :=
      fun _ _ _ => rfl
    have c1 : ∀ (x : 𝓞 I.E) Y v i, crd (x • Y) v i = I.φ v (x : I.E) * crd Y v i := by
      intro x Y v i
      have : (x • Y).map (I.φ v) = I.φ v (x : I.E) • Y.map (I.φ v) := by
        ext p q; simp [Algebra.smul_def]
      rw [c0, c0, this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have c2 : ∀ Y v i, crd (I.J⁻¹ * Yᴴ * I.J) v i = -starRingEnd ℂ (crd Y v i) := by
      intro Y v i
      rw [c0, c0, adj_frame I.J_det (hφ v) (I.P_unit v) (I.P_spec v), (hreal v ∅).2.2]
    have c3 : ∀ Y ∈ lowers F (c + 1), crd Y = 0 := by
      intro Y hY
      funext v i
      refine (hreal v {i | c + 1 ≤ deg i}).2.1 _ ?_ _ (by simp [i.2])
      rw [← hBs]
      exact (hWr v).2 _ Y hY
    let L : Submodule ℤ (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℂ) :=
      ((lowers F c).toAddSubgroup.map crd).toIntSubmodule
    have hL : ∀ z, z ∈ L ↔ ∃ Y ∈ lowers F c, crd Y = z := fun z => Iff.rfl
    obtain ⟨dL, lL, hcov⟩ := layer_covolume I.E htc _ I.n m _ I.φ I.P _ hX I.P_unit F r T T' Λ hT hΛ hFT
      U hU hUW B deg hB hBs c L (fun z => by
        rw [hL]
        refine exists_congr fun Y => and_congr_right fun _ => ?_
        exact ⟨fun h v i => by rw [← h]; rfl, fun h => funext fun v => funext fun i => (h v i).symm⟩)
    obtain ⟨D, hD1, hD2, hD3⟩ := real_domain I.E I.cm.cmUnram _ _ I.φ hX.1 L
      (fun x z hz => by
        obtain ⟨Y, hY, rfl⟩ := (hL z).1 hz
        exact (hL _).2 ⟨x • Y, Submodule.smul_mem _ _ hY, funext fun v => funext fun i => c1 x Y v i⟩)
      (fun z hz => by
        obtain ⟨Y, hY, rfl⟩ := (hL z).1 hz
        refine (hL _).2 ⟨_, neg_mem (hadjF c Y hY), funext fun v => funext fun i => ?_⟩
        rw [map_neg, Pi.neg_apply, Pi.neg_apply, c2, neg_neg])
    refine ⟨D, hD1, fun x => ?_, ?_⟩
    · obtain ⟨y, hy, hyD⟩ := hD2 x
      obtain ⟨Y, hY, hYy⟩ := (hL _).1 hy
      have hY' : w • Y ∈ lowers F c := Submodule.smul_mem _ _ hY
      have hX' := sub_mem hY' (hadjF c _ hY')
      obtain ⟨Z, hZ, hU'⟩ := GlobalTheory.T.exists_unitary_leading_term_of_skew_layer (𝓞 I.E) I.E I.n m I.J (lowers F) w hJ I.J_det hw
        (lowers_succ_le hF.1) (lowers_eq_bot hF.2.1 hF.2.2.1 hsp)
        (fun c X hX Y hY => lowers_mul_zero hX hY) hadjF c _ hX' (by
          have hu := I.J_det.isUnit
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_nonsing_inv, hJ, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
            Matrix.sub_mul, neg_sub]
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu,
            Matrix.nonsing_inv_mul _ hu, Matrix.mul_one])
      have hcX : crd (w • Y - I.J⁻¹ * (w • Y)ᴴ * I.J) = fun v i => (y v i : ℂ) := by
        funext v i
        have h1 := congrArg (I.φ v) hw
        rw [map_add, hφ, map_one] at h1
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, c2, c1, hYy, map_mul, Complex.conj_ofReal]
        linear_combination (y v i : ℂ) * h1
      generalize w • Y - I.J⁻¹ * (w • Y)ᴴ * I.J = X at hX' hU' hcX
      have hXZ : X + Z ∈ lowers F c := add_mem hX' (lowers_succ_le hF.1 c hZ)
      obtain ⟨g, hg, hgm⟩ := helt _ hU' (fun y hy => by
        rw [add_assoc, Matrix.add_mulVec, Matrix.one_mulVec]
        exact add_mem hy (hkeep c _ hXZ y hy))
      have hg1 : ∀ v, uMat (g v) - 1 = (I.P v)⁻¹ * (X + Z).map (I.φ v) * I.P v := by
        intro v
        rw [hgm, add_assoc, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)), add_sub_cancel_left]
      have hg2 : ∀ v, uMat (g v) - 1 ∈ lowers (W v) c := fun v => by
        rw [hg1]; exact (hWr v).2 _ _ hXZ
      refine ⟨g, (hΓ' g).2 ⟨hg, fun v => lowers_anti (hW v).1.1 (Nat.zero_le c) (hg2 v)⟩, hg2, ?_⟩
      convert hyD using 1
      funext v i
      rw [hg1, ← c0, map_add, c3 Z hZ, add_zero, hcX]
      simp
    · rw [hcov, hf2, hdeg, show Formalism.HermitianLatticesTheory.fDeg I.E = I.f from hf1] at hD3
      exact hD3
  choose D hD1 hD2 hD3 using hlayer
  have hnil := GlobalTheory.T.covolume_le_prod_layers_unipotent _ I.n (dimN I.n j) m I.ε (fun v c => (lowers (W v) c).restrictScalars ℝ) B deg
    (fun v c => lowers_succ_le (hW v).1.1 c) (fun v => by rw [hbot]; rfl)
    (fun v c X hX Y hY => lowers_mul_zero hX hY) hadj
    (fun v i k => by rw [hB]; split_ifs <;> simp)
    (fun v c X => by
      rw [← (hreal v _).1, ← hBs]; rfl) ν (fun v => by have := hν v; rwa [hN] at this) Γ D
    (fun γ hγ => ((hΓ' γ).1 hγ).2) hD1 hD2
  simp only [hN]
  refine le_trans (le_trans (covol_mono_left (fun g hg => ?_) _ _) hnil) ?_
  · obtain ⟨⟨γ, h1, h2, h3⟩, h4⟩ := (hΓ' g).1 hg
    exact ⟨γ, h1, h2, h3, h4⟩
  refine (Finset.prod_le_prod' fun c _ => hD3 c).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun c _ => Real.sqrt_nonneg _]
  congr 1
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv I.E := by
    have : 0 < |(discr I.E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero I.E)
    unfold Formalism.HermitianLatticesTheory.vInv
    positivity
  have hpos : ∀ b, 0 < pieceHt (frm I (1, xf)) F b := fun b => by
    have h := fun b => (Formalism.HN.plLat _ _ _ (bas I) (frm I (1, xf))
      (GlobalTheory.PointEquivariance.frm_det I (1, xf)) (F b) (Submodule.FG.of_le hfg (hle b))).2.2
    exact div_pos (h _) (h _)
  have hlp : 0 ≤ layerProd I.n I.f j
      (fun i => Formalism.HN.sizeQ (bas I) (frm I (1, xf)) (S i.succ) (S i.castSucc)) id := by
    have := fun i => (hτ i).1
    unfold layerProd
    refine mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => ?_)
      (Finset.prod_nonneg fun i _ => ?_)
    · have h1 := this i; have h2 := this k
      simp only [id]
      positivity
    · have := this i
      simp only [id]
      positivity
  rw [← Real.sqrt_prod _ (fun c _ => by
    have := hpos
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun b _ =>
      mul_nonneg (by positivity) (div_pos (pow_pos (hpos _) _) (pow_pos (hpos _) _)).le))]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [← GlobalTheory.T.isotropicFlagUnipotentDim_eq_sum_pairs I.n a j r hrj hra hr0, GlobalTheory.T.prod_layer_height_quotients_eq_sq I.n I.f a j r _ _ hrj hra hr0 hτ hha hh1, ← mul_assoc,
    ← mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hlp, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring
end GlobalTheory.RadCov
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unipotentRadical_integral_points_covolume : RadicalCovolume := by
  first | exact @GlobalTheory.RadCov.radicalCovolume | exact GlobalTheory.RadCov.radicalCovolume | (intros; apply GlobalTheory.RadCov.radicalCovolume <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabRing
open Formalism.UG
theorem exists_emb_block {R : Type} [CommRing R] (σ : R →+* R) {n m k : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (J : Matrix n n R) (J' : Matrix m m R) (X : Matrix n k R) (U : Matrix k n R)
    (A : Matrix n m R) (A' : Matrix m n R)
    (hB : IsUnit (cT σ X * J * X)) (hXA : cT σ X * J * A = 0) (hAX : cT σ A * J * X = 0)
    (hJ : cT σ A * J * A = J') (h1 : A' * A = 1) (h2 : A' * X = 0) (h3 : U * A = 0) (h4 : U * X = 1)
    (h5 : X * U + A * A' = 1) :
    ∃ j : UJ σ J' →* UJ σ J,
      (∀ g, ((j g : GL n R) : Matrix n n R) = X * U + A * ((g : GL m R) : Matrix m m R) * A') ∧
      ∀ h : UJ σ J, ((h : GL n R) : Matrix n n R) * X = X → h ∈ j.range := by
  have hmul : ∀ g g' : Matrix m m R,
      (X * U + A * g * A') * (X * U + A * g' * A') = X * U + A * (g * g') * A' := by
    intro g g'
    calc (X * U + A * g * A') * (X * U + A * g' * A')
        = X * (U * X) * U + X * (U * A) * g' * A' + (A * g * (A' * X) * U + A * g * (A' * A) * g' * A') := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = _ := by rw [h1, h2, h3, h4]; simp [Matrix.mul_assoc]
  have hone : X * U + A * (1 : Matrix m m R) * A' = 1 := by rw [Matrix.mul_one, h5]
  have hform : ∀ g : Matrix m m R, cT σ (X * U + A * g * A') * J * (X * U + A * g * A')
      = cT σ U * (cT σ X * J * X) * U + cT σ A' * (cT σ g * J' * g) * A' := by
    intro g
    calc cT σ (X * U + A * g * A') * J * (X * U + A * g * A')
        = cT σ U * (cT σ X * J * X) * U + cT σ U * (cT σ X * J * A) * g * A'
          + (cT σ A' * cT σ g * (cT σ A * J * X) * U
            + cT σ A' * (cT σ g * (cT σ A * J * A) * g) * A') := by
          simp only [cT_add_rect, _root_.Formalism.UG.cT_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = _ := by rw [hXA, hAX, hJ]; simp
  have hJJ : cT σ U * (cT σ X * J * X) * U + cT σ A' * J' * A' = J := by
    have := hform 1
    rw [hone] at this
    simpa [_root_.Formalism.UG.cT_one] using this.symm
  let j0 : GL m R → GL n R := fun g =>
    ⟨X * U + A * (g : Matrix m m R) * A', X * U + A * ((g⁻¹ : GL m R) : Matrix m m R) * A',
      by rw [hmul, Units.mul_inv, hone], by rw [hmul, Units.inv_mul, hone]⟩
  have hmem : ∀ g : UJ σ J', j0 g ∈ UJ σ J := by
    intro g
    have hg : cT σ ((g : GL m R) : Matrix m m R) * J' * ((g : GL m R) : Matrix m m R) = J' := g.2
    change cT σ (X * U + A * ((g : GL m R) : Matrix m m R) * A') * J
      * (X * U + A * ((g : GL m R) : Matrix m m R) * A') = J
    rw [hform, hg, hJJ]
  let j : UJ σ J' →* UJ σ J :=
    { toFun := fun g => ⟨j0 g, hmem g⟩
      map_one' := by
        apply Subtype.ext; apply Units.ext
        exact hone
      map_mul' := by
        intro g g'
        apply Subtype.ext; apply Units.ext
        exact (hmul _ _).symm }
  refine ⟨j, fun g => rfl, ?_⟩
  have hXJ : cT σ X * J = cT σ X * J * X * U := by
    calc cT σ X * J = cT σ X * J * (X * U + A * A') := by rw [h5, Matrix.mul_one]
      _ = cT σ X * J * X * U + cT σ X * J * A * A' := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hXA]; simp
  have key : ∀ h : Matrix n n R, cT σ h * J * h = J → h * X = X → A * (A' * h * A) = h * A := by
    intro h hh hX
    have e1 : cT σ X * J * X * (U * h * A) = 0 := by
      calc cT σ X * J * X * (U * h * A) = (cT σ X * J * X * U) * h * A := by
            simp only [Matrix.mul_assoc]
        _ = cT σ (h * X) * J * h * A := by rw [← hXJ, hX]
        _ = cT σ X * (cT σ h * J * h) * A := by simp only [_root_.Formalism.UG.cT_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hh, hXA]
    have e2 : U * h * A = 0 := by
      obtain ⟨b, hb⟩ := hB
      rw [← hb] at e1
      calc U * h * A = ((b⁻¹ : GL k R) : Matrix k k R) * (b : Matrix k k R) * (U * h * A) := by
            rw [Units.inv_mul, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, e1, Matrix.mul_zero]
    calc A * (A' * h * A) = X * (U * h * A) + A * (A' * h * A) := by rw [e2]; simp
      _ = (X * U + A * A') * h * A := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = h * A := by rw [h5, Matrix.one_mul]
  intro h hX
  have hh : cT σ ((h : GL n R) : Matrix n n R) * J * ((h : GL n R) : Matrix n n R) = J := h.2
  have hh' : cT σ (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * J
      * (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) = J := (h⁻¹).2
  have hX' : (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * X = X := by
    conv_lhs => rw [← hX]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have k1 := key _ hh hX
  have k2 := key _ hh' hX'
  let g : GL m R := ⟨A' * ((h : GL n R) : Matrix n n R) * A,
    A' * (((h : GL n R)⁻¹ : GL n R) : Matrix n n R) * A,
    by rw [Matrix.mul_assoc _ A, k2, Matrix.mul_assoc A', ← Matrix.mul_assoc _ _ A, Units.mul_inv,
      Matrix.one_mul, h1],
    by rw [Matrix.mul_assoc _ A, k1, Matrix.mul_assoc A', ← Matrix.mul_assoc _ _ A, Units.inv_mul,
      Matrix.one_mul, h1]⟩
  have hg : g ∈ UJ σ J' := by
    change cT σ (A' * ((h : GL n R) : Matrix n n R) * A) * J'
      * (A' * ((h : GL n R) : Matrix n n R) * A) = J'
    calc cT σ (A' * ((h : GL n R) : Matrix n n R) * A) * J' * (A' * ((h : GL n R) : Matrix n n R) * A)
        = cT σ (A * (A' * ((h : GL n R) : Matrix n n R) * A)) * J
          * (A * (A' * ((h : GL n R) : Matrix n n R) * A)) := by
          rw [cT_mul σ A, ← hJ]; simp only [Matrix.mul_assoc]
      _ = cT σ A * (cT σ ((h : GL n R) : Matrix n n R) * J * ((h : GL n R) : Matrix n n R)) * A := by
          rw [k1]; simp only [_root_.Formalism.UG.cT_mul, Matrix.mul_assoc]
      _ = J' := by rw [hh, hJ]
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  change X * U + A * (A' * ((h : GL n R) : Matrix n n R) * A) * A' = ((h : GL n R) : Matrix n n R)
  rw [k1]
  calc X * U + ((h : GL n R) : Matrix n n R) * A * A'
      = ((h : GL n R) : Matrix n n R) * X * U + ((h : GL n R) : Matrix n n R) * A * A' := by rw [hX]
    _ = ((h : GL n R) : Matrix n n R) * (X * U + A * A') := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by rw [h5, Matrix.mul_one]
end GlobalTheory.StabRing
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabRing
open Formalism.UG
theorem exists_emb : ∀ (R : Type) [CommRing R] (σ : R →+* R) (n m : ℕ) (J : Matrix (Fin n) (Fin n) R) (J' : Matrix (Fin m) (Fin m) R) (x u : Fin n → R) (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R), IsUnit ((fun i => σ (x i)) ⬝ᵥ (J *ᵥ x)) → (fun i => σ (x i)) ᵥ* (J * A) = 0 → Formalism.UG.cT σ A *ᵥ (J *ᵥ x) = 0 → Formalism.UG.cT σ A * J * A = J' → A' * A = 1 → A' *ᵥ x = 0 → u ᵥ* A = 0 → u ⬝ᵥ x = 1 → vecMulVec x u + A * A' = 1 → ∃ j : Formalism.UG.UJ σ J' →* Formalism.UG.UJ σ J, (∀ g, ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = vecMulVec x u + A * ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * A') ∧ ∀ h : Formalism.UG.UJ σ J, ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ x = x → h ∈ j.range := by
  intro R _ σ n m J J' x u A A' hB hXA hAX hJ h1 h2 h3 h4 h5
  have hc : cT σ (replicateCol Unit x) = replicateRow Unit (fun i => σ (x i)) := by
    ext i j; simp [cT]
  rw [vecMulVec_eq Unit] at h5 ⊢
  obtain ⟨j, hj1, hj2⟩ := exists_emb_block σ J J' (replicateCol Unit x) (replicateRow Unit u) A A'
    (by
      rw [hc, Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol,
        Matrix.isUnit_iff_isUnit_det]
      simpa using hB)
    (by rw [hc, Matrix.mul_assoc, ← replicateRow_vecMul, hXA]; simp)
    (by rw [Matrix.mul_assoc, ← replicateCol_mulVec, ← replicateCol_mulVec, hAX]; simp)
    hJ h1
    (by rw [← replicateCol_mulVec, h2]; simp)
    (by rw [← replicateRow_vecMul, h3]; simp)
    (by rw [replicateRow_mul_replicateCol, h4]; ext i j; simp)
    h5
  exact ⟨j, hj1, fun h hx => hj2 h (by rw [← replicateCol_mulVec, hx])⟩
end GlobalTheory.StabRing
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_unitary_orthogonal_embedding_stabilizer : ∀ (R : Type) [CommRing R] (σ : R →+* R) (n m : ℕ) (J : Matrix (Fin n) (Fin n) R) (J' : Matrix (Fin m) (Fin m) R) (x u : Fin n → R) (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R), IsUnit ((fun i => σ (x i)) ⬝ᵥ (J *ᵥ x)) → (fun i => σ (x i)) ᵥ* (J * A) = 0 → Formalism.UG.cT σ A *ᵥ (J *ᵥ x) = 0 → Formalism.UG.cT σ A * J * A = J' → A' * A = 1 → A' *ᵥ x = 0 → u ᵥ* A = 0 → u ⬝ᵥ x = 1 → vecMulVec x u + A * A' = 1 → ∃ j : Formalism.UG.UJ σ J' →* Formalism.UG.UJ σ J, (∀ g, ((j g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = vecMulVec x u + A * ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * A') ∧ ∀ h : Formalism.UG.UJ σ J, ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ x = x → h ∈ j.range := by
  first | exact @GlobalTheory.StabRing.exists_emb | exact GlobalTheory.StabRing.exists_emb | (intros; apply GlobalTheory.StabRing.exists_emb <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabUnfold
theorem exists_closedEmbedding_unitary_orthogonal (n m : ℕ) (ε : Fin n → Bool) (ε' : Fin m → Bool) (s : Bool)
    (x₀ : Fin n → ℂ) (B : Matrix (Fin n) (Fin m) ℂ) (hn : m + 1 = n) (hq : qEps ε x₀ = sgn ℝ s)
    (hx : star x₀ ᵥ* (Formalism.REAL.Jm ε * B) = 0) (hB : Bᴴ * Formalism.REAL.Jm ε * B = Formalism.REAL.Jm ε') :
    ∃ j : Formalism.REAL.UJ ε' →* Formalism.REAL.UJ ε, Topology.IsClosedEmbedding j ∧
      ∀ g, uMat (j g) *ᵥ x₀ = x₀ ∧ uMat (j g) * B = B * uMat g := by
  unfold uMat
  have hJh : (Formalism.REAL.Jm ε)ᴴ = Formalism.REAL.Jm ε := by
    unfold Formalism.REAL.Jm
    rw [diagonal_conjTranspose]
    congr 1
    funext a
    by_cases h : ε a <;> simp [h]
  have hdet : (Formalism.REAL.Jm ε').det ≠ 0 := by
    unfold Formalism.REAL.Jm
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by by_cases h : ε' a <;> simp [h]
  have hβ : star x₀ ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ x₀) ≠ 0 := by
    rw [star_dot_Jm, hq]
    cases s <;> simp [sgn]
  obtain ⟨u, A', hA'B, hA'x, huB, hux, hres, hBJx⟩ :=
    exists_dual_of_anisotropic_orthogonal ℂ n m (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε') x₀ B hn hJh hdet hβ hx hB
  have hcT : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ), Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by
    intro p q M
    ext i k
    simp [Formalism.UG.cT, Matrix.conjTranspose_apply, Complex.star_def]
  have hstar : (fun i => starRingEnd ℂ (x₀ i)) = star x₀ := by
    funext i
    simp [Complex.star_def]
  obtain ⟨j, hjmat, hjrange⟩ := GlobalTheory.T.exists_unitary_orthogonal_embedding_stabilizer ℂ (starRingEnd ℂ) n m (Formalism.REAL.Jm ε) (Formalism.REAL.Jm ε') x₀ u B A'
    (by rw [hstar]; exact isUnit_iff_ne_zero.mpr hβ) (by rw [hstar]; exact hx) (by rw [hcT]; exact hBJx)
    (by rw [hcT]; exact hB) hA'B hA'x huB hux hres
  obtain ⟨jj, hjj, hrange⟩ : ∃ jj : Formalism.REAL.UJ ε' →* Formalism.REAL.UJ ε,
      (∀ g, ((jj g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        vecMulVec x₀ u + B * ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * A') ∧
      ∀ h : Formalism.REAL.UJ ε, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x₀ = x₀ → ∃ g, jj g = h := by
    refine ⟨(MulEquiv.subgroupCongr (realUJ_eq ε)).toMonoidHom.comp
      (j.comp (MulEquiv.subgroupCongr (realUJ_eq ε')).symm.toMonoidHom), fun g => hjmat _, ?_⟩
    intro h hh
    obtain ⟨g', hg'⟩ := hjrange ((MulEquiv.subgroupCongr (realUJ_eq ε)).symm h) hh
    refine ⟨MulEquiv.subgroupCongr (realUJ_eq ε') g', ?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val hg'
  have h0 : vecMulVec x₀ u * B = 0 := by
    ext i k
    have hk := congrFun huB k
    simp only [vecMul, dotProduct, Pi.zero_apply] at hk
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, mul_assoc, ← Finset.mul_sum, hk, mul_zero]
  have hv : vecMulVec x₀ u *ᵥ x₀ = x₀ := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ k, u k * x₀ k = 1 from hux, mul_one]
  have hfix : ∀ g, ((jj g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x₀ = x₀ := by
    intro g
    rw [hjj, add_mulVec, hv, ← mulVec_mulVec, hA'x, mulVec_zero, add_zero]
  have hcomm : ∀ g, ((jj g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B =
      B * ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
    intro g
    rw [hjj, Matrix.add_mul, h0, zero_add, Matrix.mul_assoc (B * _), hA'B, Matrix.mul_one]
  have hback : ∀ M : Matrix (Fin m) (Fin m) ℂ, A' * (vecMulVec x₀ u + B * M * A') * B = M := by
    intro M
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc A' (vecMulVec x₀ u), h0, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc, Matrix.mul_assoc, hA'B, Matrix.mul_one, ← Matrix.mul_assoc, hA'B, Matrix.one_mul]
  have hval' : Continuous fun g : Formalism.REAL.UJ ε' => ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv' : Continuous fun g : Formalism.REAL.UJ ε' => (((g : GL (Fin m) ℂ)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  have hjinv : ∀ g, ((((jj g : GL (Fin n) ℂ))⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      vecMulVec x₀ u + B * (((g : GL (Fin m) ℂ)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * A' := by
    intro g
    have h1 := hjj g⁻¹
    rw [map_inv] at h1
    exact h1
  have hcont : Continuous jj := by
    refine continuous_induced_rng.2 ?_
    rw [Units.continuous_iff]
    constructor
    · exact Continuous.congr (continuous_const.add ((continuous_const.matrix_mul hval').matrix_mul continuous_const))
        fun g => (hjj g).symm
    · exact Continuous.congr (continuous_const.add ((continuous_const.matrix_mul hinv').matrix_mul continuous_const))
        fun g => (hjinv g).symm
  let ψ : Formalism.REAL.UJ ε → Matrix (Fin m) (Fin m) ℂ × (Matrix (Fin m) (Fin m) ℂ)ᵐᵒᵖ := fun h =>
    (A' * ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B,
      MulOpposite.op (A' * (((h : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B))
  have hψc : Continuous ψ := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.matrix_mul (Units.continuous_val.comp continuous_subtype_val)).matrix_mul
        continuous_const
    · exact MulOpposite.continuous_op.comp ((continuous_const.matrix_mul
        (Units.continuous_coe_inv.comp continuous_subtype_val)).matrix_mul continuous_const)
  have hψ : ∀ g, ψ (jj g) = Units.embedProduct _ (g : GL (Fin m) ℂ) := by
    intro g
    refine Prod.ext ?_ ?_
    · show A' * ((jj g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B = ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
      rw [hjj, hback]
    · show MulOpposite.op (A' * ((((jj g : GL (Fin n) ℂ))⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * B) =
        MulOpposite.op ((((g : GL (Fin m) ℂ))⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
      rw [hjinv, hback]
  have hind : Topology.IsInducing jj := by
    refine Topology.IsInducing.of_comp hcont hψc ?_
    have he : ψ ∘ jj = fun g : Formalism.REAL.UJ ε' => Units.embedProduct _ (g : GL (Fin m) ℂ) := funext hψ
    rw [he]
    exact Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal
  have hinj : Function.Injective jj := by
    intro a b hab
    have hc := congrArg ψ hab
    rw [hψ, hψ] at hc
    exact Subtype.ext (Units.ext (congrArg Prod.fst hc))
  have hrng : Set.range jj = {h : Formalism.REAL.UJ ε | ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x₀ = x₀} := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩
      exact hfix g
    · intro hh
      exact hrange h hh
  have hclosed : IsClosed (Set.range jj) := by
    rw [hrng]
    exact isClosed_eq ((Units.continuous_val.comp continuous_subtype_val).matrix_mulVec continuous_const)
      continuous_const
  exact ⟨jj, ⟨⟨hind, hinj⟩, hclosed⟩, fun g => ⟨hfix g, hcomm g⟩⟩
end GlobalTheory.StabUnfold
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
namespace GlobalTheory.UnitaryVolume
theorem volume_zero (c : ℝ) (hc : IsGauge (allPos 0) c) :
    c * (Formalism.REAL.muG (allPos 0) Set.univ).toReal = volU 0 := by
  have h1 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (0 ^ 2))) 1)).toReal = 1 := by
    change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal = 1
    have e : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x => by rw [Subsingleton.elim x 0]; simp
    rw [e, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet]
    simp [volume_pi, Measure.pi_univ]
  unfold IsGauge at hc
  rw [h1] at hc
  have h2 : Filter.Tendsto (fun _ : ℝ => c * (Formalism.REAL.muG (allPos 0) Set.univ).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have e : {g : Formalism.REAL.UJ (allPos 0) | Real.sqrt (Formalism.REAL.hs (uMat g - 1)) ≤ r} = Set.univ :=
      Set.eq_univ_of_forall fun g => by
        simpa [Formalism.REAL.hs] using le_of_lt hr
    rw [e]
    simp
  rw [tendsto_const_nhds_iff.1 h2]
  simp [volU, sphV]
end GlobalTheory.UnitaryVolume
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
namespace GlobalTheory.UnitaryVolume
theorem volume_unitary : ∀ (N : ℕ) (c : ℝ), IsGauge (allPos N) c →
    c * (Formalism.REAL.muG (allPos N) Set.univ).toReal = volU N := by
  intro N
  induction N with
  | zero => exact volume_zero
  | succ n ih =>
    intro c hc
    obtain ⟨c₀, hc₀, -, hu⟩ := GlobalTheory.GaugeConst.gauge_exists_pos_unique (n + 1) (allPos (n + 1))
    have hcpos : 0 < c := by rw [hu c hc]; exact hc₀
    obtain ⟨c', hc'pos, hc', -⟩ := GlobalTheory.GaugeConst.gauge_exists_pos_unique n (allPos n)
    have hv := ih c' hc'
    let x₀ : Fin (n + 1) → ℂ := Pi.single 0 1
    let B : Matrix (Fin (n + 1)) (Fin n) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).submatrix id Fin.succ
    have hq : qEps (allPos (n + 1)) x₀ = sgn ℝ true := by
      simp [qEps, sgn, allPos, x₀, Fin.sum_univ_succ]
    have hx : star x₀ ᵥ* (Formalism.REAL.Jm (allPos (n + 1)) * B) = 0 := by
      rw [Jm_allPos, Matrix.one_mul]
      funext k
      simp [Matrix.vecMul, dotProduct, x₀, B, Fin.sum_univ_succ, Matrix.one_apply, (Fin.succ_ne_zero k).symm]
    have hB : Bᴴ * Formalism.REAL.Jm (allPos (n + 1)) * B = Formalism.REAL.Jm (allPos n) := by
      rw [Jm_allPos, Jm_allPos, Matrix.mul_one]
      ext a b
      simp [Matrix.mul_apply, B, Matrix.one_apply, eq_comm]
    obtain ⟨j, -, hj⟩ := GlobalTheory.StabUnfold.exists_closedEmbedding_unitary_orthogonal (n + 1) n _ _ true x₀ B rfl
      hq hx hB
    have hV : ENNReal.ofReal c' * Formalism.REAL.muG (allPos n) Set.univ = ENNReal.ofReal (volU n) := by
      rw [← hv, ENNReal.ofReal_mul hc'pos.le, ENNReal.ofReal_toReal (muG_univ_lt_top n).ne]
    have key := GlobalTheory.T.gauge_measure_quotient_unitaryJ_vector_stabiliser n _ _ true x₀ B j hq hx hB hj c c' hc hc'
      (fun _ => ENNReal.ofReal (volU n)⁻¹) measurable_const (fun g => by
        rw [lintegral_const, mul_left_comm, hV, ← ENNReal.ofReal_mul (inv_pos.2 (volU_pos n)).le,
          inv_mul_cancel₀ (volU_pos n).ne', ENNReal.ofReal_one])
    have hs : sgn ℝ true = 1 := by simp [sgn]
    simp only [x₀, gauss_inv_single, lintegral_const] at key
    rw [hs, GlobalTheory.GaussMean.Sphere.gaussDens_sphere] at key
    have k2 := congrArg ENNReal.toReal key
    have hp := volU_pos n
    have hπ := Real.pi_pos
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (inv_pos.2 hp).le,
      ENNReal.toReal_ofReal (by positivity)] at k2
    rw [volU_succ]
    have he := Real.exp_pos (-1)
    have hf : (0 : ℝ) < n.factorial := by positivity
    field_simp at k2 ⊢
    linarith
end GlobalTheory.UnitaryVolume
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq : ∀ (N : ℕ) (c : ℝ), IsGauge (allPos N) c → c * (Formalism.REAL.muG (allPos N) Set.univ).toReal = volU N := by
  first | exact @GlobalTheory.UnitaryVolume.volume_unitary | exact GlobalTheory.UnitaryVolume.volume_unitary | (intros; apply GlobalTheory.UnitaryVolume.volume_unitary <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas.LeviCompact
theorem volume_range : ∀ (n : ℕ) (ε : Fin n → Bool) (ι : Type) [Fintype ι] (m : ι → ℕ) (w : ι → ℝ) (Φ : (∀ i, Formalism.REAL.UJ (allPos (m i))) →* Formalism.REAL.UJ ε), (∀ i, 0 < w i) → Continuous Φ → Function.Injective Φ → (∀ g, Formalism.REAL.hs (uMat (Φ g) - 1) = ∑ i, w i * Formalism.REAL.hs (uMat (g i) - 1)) → ∀ μ, IsGaugeSub (Set.range Φ) (∑ i, m i ^ 2) μ → μ Set.univ = ENNReal.ofReal (∏ i, volU (m i) * w i ^ (((m i : ℝ)) ^ 2 / 2)) := by
  intro n ε ι _ m w Φ hw hc hi hhs μ hμ
  obtain ⟨h0, hinv, hlim⟩ := hμ
  have hcpt : ∀ i, CompactSpace (Formalism.REAL.UJ (allPos (m i))) := fun i => compactSpace_allPos _
  choose c hcpos hcg _ using fun i => GlobalTheory.GaugeConst.gauge_exists_pos_unique (m i) (allPos (m i))
  set νi : ∀ i, Measure (Formalism.REAL.UJ (allPos (m i))) :=
    fun i => ENNReal.ofReal (c i) • Formalism.REAL.muG (allPos (m i)) with hνi
  have hfin : ∀ i, IsFiniteMeasure (νi i) := fun i => ⟨by
    simp only [hνi, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hhaar : ∀ i, (νi i).IsHaarMeasure := fun i =>
    Measure.IsHaarMeasure.smul _ (by simpa using hcpos i) ENNReal.ofReal_ne_top
  set ν : Measure (∀ i, Formalism.REAL.UJ (allPos (m i))) := Measure.pi νi with hν
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (∑ i, m i ^ 2))) 1) with hV
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  obtain ⟨r, hr0, hrfin⟩ : ∃ r : ℝ, 0 < r ∧ μ {g | Real.sqrt (Formalism.REAL.hs (uMat g - 1)) ≤ r} ≠ ⊤ := by
    have e1 := hlim.eventually (gt_mem_nhds (show V < V + 1 from ENNReal.lt_add_right hVtop one_ne_zero))
    have e2 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, h1, h2⟩ := (e1.and e2).exists
    refine ⟨r, h2, fun htop => ?_⟩
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h1
    exact absurd h1 (not_lt.2 le_top)
  set U := {g : Formalism.REAL.UJ ε | Real.sqrt (Formalism.REAL.hs (uMat g - 1)) < r} with hU
  have hUo : IsOpen U := isOpen_lt (Real.continuous_sqrt.comp (continuous_hs_uMat ε)) continuous_const
  have hu1 : uMat (1 : Formalism.REAL.UJ ε) = 1 := rfl
  have hU1 : (1 : Formalism.REAL.UJ ε) ∈ U := by simp [hU, Formalism.REAL.hs, hu1, hr0]
  have hUfin : μ U ≠ ⊤ := ne_top_of_le_ne_top hrfin (measure_mono fun g (hg : g ∈ U) => by
    simp only [hU, Set.mem_setOf_eq] at hg ⊢; exact hg.le)
  obtain ⟨α, hα⟩ := exists_eq_mul_preimage ν Φ hc hi μ h0 hinv hUo hU1 hUfin
  have hfac : ∀ i, Filter.Tendsto (fun r : ℝ => νi i {x | Real.sqrt (Formalism.REAL.hs (uMat x - 1)) ≤ r} /
      ENNReal.ofReal (r ^ (m i ^ 2))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m i ^ 2))) 1))) := by
    intro i
    have hg := hcg i
    unfold GlobalTheory.Count.IsGauge at hg
    have h1 := ENNReal.tendsto_ofReal hg
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [hνi, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos (pow_pos hr _), ENNReal.ofReal_mul (hcpos i).le,
      ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  have hprod := GlobalTheory.T.smallBall_asymptotics_pi_weighted ι (fun i => Formalism.REAL.UJ (allPos (m i))) νi (fun i x => Formalism.REAL.hs (uMat x - 1))
    (fun i => m i ^ 2) w (fun i => (continuous_hs_uMat _).measurable)
    (fun i x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hw hfac
  set K : ℝ := ∏ i, w i ^ (-(((m i ^ 2 : ℕ) : ℝ) / 2)) with hK
  have hpre : ∀ r, Φ ⁻¹' {g | Real.sqrt (Formalism.REAL.hs (uMat g - 1)) ≤ r} =
      {x | Real.sqrt (∑ i, w i * Formalism.REAL.hs (uMat (x i) - 1)) ≤ r} := by
    intro r; ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, hhs]
  have hlim2 : Filter.Tendsto (fun r : ℝ => (α : ENNReal) * (ν {x | Real.sqrt (∑ i, w i * Formalism.REAL.hs (uMat (x i) - 1)) ≤ r} /
      ENNReal.ofReal (r ^ (∑ i, m i ^ 2)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds V) := by
    refine hlim.congr' (Filter.Eventually.of_forall fun r => ?_)
    simp only
    rw [hα, hpre, mul_div_assoc]
  have hlim3 := ENNReal.Tendsto.const_mul hprod (Or.inr (ENNReal.coe_ne_top (r := α)))
  have heq : V = (α : ENNReal) * (ENNReal.ofReal K * V) := tendsto_nhds_unique hlim2 hlim3
  have h1 : (α : ENNReal) * ENNReal.ofReal K = 1 := by
    have e : V = ((α : ENNReal) * ENNReal.ofReal K) * V := by rw [mul_assoc]; exact heq
    calc _ = ((α : ENNReal) * ENNReal.ofReal K) * V / V := (ENNReal.mul_div_cancel_right hV0 hVtop).symm
      _ = V / V := by rw [← e]
      _ = 1 := ENNReal.div_self hV0 hVtop
  have hKpos : 0 < K := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hw i) _
  have hvol0 : ∀ i, 0 ≤ volU (m i) := fun i => by
    rw [← GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq (m i) (c i) (hcg i)]; exact mul_nonneg (hcpos i).le ENNReal.toReal_nonneg
  have hνu : ν Set.univ = ∏ i, ENNReal.ofReal (volU (m i)) := by
    rw [hν, Measure.pi_univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hνi, Measure.smul_apply, smul_eq_mul]
    rw [← GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq (m i) (c i) (hcg i), ENNReal.ofReal_mul (hcpos i).le,
      ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  rw [hα, Set.preimage_univ, hνu, ENNReal.eq_inv_of_mul_eq_one_left h1, ← ENNReal.ofReal_inv_of_pos hKpos,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hvol0 i), ← ENNReal.ofReal_mul (inv_nonneg.2 hKpos.le)]
  congr 1
  rw [Finset.prod_mul_distrib, mul_comm, hK, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_neg (hw i).le, inv_inv]
  push_cast
  ring_nf
end GlobalTheory.FlagMeas.LeviCompact
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas.LeviCompact
private theorem levi_lemma {n a p' q' : ℕ} {j : Fin a → ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (T : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (P : Matrix (Fin n) (Fin p') ℂ) (Q : Matrix (Fin n) (Fin q') ℂ)
    (K : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ) (U : Matrix (Fin p') (Fin p') ℂ) (V : Matrix (Fin q') (Fin q') ℂ)
    (hJJ : J * J = 1) (hJP : J * P = P) (hJQ : J * Q = -Q) (e1 : Pᴴ * J = Pᴴ) (e2 : Qᴴ * J = -Qᴴ)
    (hJH : Jᴴ = J) :
    J * (∑ i, T i * K i * (T i)ᴴ + (∑ i, J * T i * K i * (J * T i)ᴴ + (P * U * Pᴴ + Q * V * Qᴴ))) =
      (∑ i, T i * K i * (T i)ᴴ + (∑ i, J * T i * K i * (J * T i)ᴴ + (P * U * Pᴴ + Q * V * Qᴴ))) * J := by
  have a1 : ∀ {r : ℕ} (X : Matrix (Fin n) (Fin r) ℂ), J * (J * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have a2 : ∀ {r : ℕ} (X : Matrix (Fin p') (Fin r) ℂ), J * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hJP]
  have a3 : ∀ {r : ℕ} (X : Matrix (Fin q') (Fin r) ℂ), J * (Q * X) = -(Q * X) := fun X => by
    rw [← Matrix.mul_assoc, hJQ, Matrix.neg_mul]
  simp only [Matrix.conjTranspose_mul, hJH, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_assoc, a1, a2, a3, e1, e2, hJJ, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Finset.sum_add_distrib]
  abel
end GlobalTheory.FlagMeas.LeviCompact
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas.LeviCompact
set_option maxHeartbeats 1000000
theorem volume_maxK_inter_flagM : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∀ μ, IsGaugeSub (maxK ε ∩ flagM ε W) ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) μ → μ Set.univ = ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) * volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) := by
  intro n ε p q hp hq a j W hW μ hμ
  obtain ⟨T, P, Q, hTT, hTo, hTJT, hTP, hTQ, hPP, hQQ, hJP, hJQ, hsum, hmem⟩ :=
    exists_frame n ε p q hp hq a j W hW
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := Formalism.REAL.Jm_mul_self ε
  have hJH : (Formalism.REAL.Jm ε)ᴴ = Formalism.REAL.Jm ε := Formalism.REAL.Jm_conjTranspose ε
  have hJJ' : ∀ {r : ℕ} (X : Matrix (Fin n) (Fin r) ℂ), Formalism.REAL.Jm ε * (Formalism.REAL.Jm ε * X) = X := by
    intro r X; rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hJP' : ∀ {r : ℕ} (X : Matrix (Fin (p - ∑ i, j i)) (Fin r) ℂ), Formalism.REAL.Jm ε * (P * X) = P * X := by
    intro r X; rw [← Matrix.mul_assoc, hJP]
  have hJQ' : ∀ {r : ℕ} (X : Matrix (Fin (q - ∑ i, j i)) (Fin r) ℂ), Formalism.REAL.Jm ε * (Q * X) = -(Q * X) := by
    intro r X; rw [← Matrix.mul_assoc, hJQ, Matrix.neg_mul]
  have e1 : Pᴴ * Formalism.REAL.Jm ε = Pᴴ := by
    rw [← hJH, ← Matrix.conjTranspose_mul, hJP]
  have e2 : Qᴴ * Formalism.REAL.Jm ε = -Qᴴ := by
    rw [← hJH, ← Matrix.conjTranspose_mul, hJQ, Matrix.conjTranspose_neg]
  have hPT : ∀ k, Pᴴ * T k = 0 := by
    intro k
    have h := congrArg Matrix.conjTranspose (hTP k)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
  have hQT : ∀ k, Qᴴ * T k = 0 := by
    intro k
    have h := congrArg Matrix.conjTranspose (hTQ k)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
  have hPQ : Pᴴ * Q = 0 := by
    have hx : Pᴴ * Q = -(Pᴴ * Q) := by
      calc Pᴴ * Q = Pᴴ * Formalism.REAL.Jm ε * Q := by rw [e1]
        _ = -(Pᴴ * Q) := by rw [Matrix.mul_assoc, hJQ, Matrix.mul_neg]
    ext c d
    have h := congrFun (congrFun hx c) d
    simp only [Matrix.neg_apply] at h
    rw [Matrix.zero_apply]
    linear_combination h / 2
  have hQP : Qᴴ * P = 0 := by
    have h := congrArg Matrix.conjTranspose hPQ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
  let m : Fin a ⊕ (Unit ⊕ Unit) → ℕ := Sum.elim j (Sum.elim (fun _ => p - ∑ i, j i) (fun _ => q - ∑ i, j i))
  let π : Fin a ⊕ (Fin a ⊕ (Unit ⊕ Unit)) → Fin a ⊕ (Unit ⊕ Unit) := Sum.elim Sum.inl (Sum.elim Sum.inl Sum.inr)
  let S : ∀ s, Matrix (Fin n) (Fin (m (π s))) ℂ := fun s => match s with
    | Sum.inl i => T i
    | Sum.inr (Sum.inl i) => Formalism.REAL.Jm ε * T i
    | Sum.inr (Sum.inr (Sum.inl _)) => P
    | Sum.inr (Sum.inr (Sum.inr _)) => Q
  have hsurj : Function.Surjective π := by
    rintro (i | u)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inr u), rfl⟩
  have horth : ∀ s, (S s)ᴴ * S s = 1 := by
    rintro (i | i | u | u)
    · exact hTT i
    · show (Formalism.REAL.Jm ε * T i)ᴴ * (Formalism.REAL.Jm ε * T i) = 1
      rw [Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc, hJJ', hTT]
    · exact hPP
    · exact hQQ
  have hcross : ∀ s t, s ≠ t → (S s)ᴴ * S t = 0 := by
    rintro (i | i | u | u) (k | k | v | v) hst
    · exact hTo i k fun h => hst (h ▸ rfl)
    · show (T i)ᴴ * (Formalism.REAL.Jm ε * T k) = 0
      rw [← Matrix.mul_assoc, hTJT]
    · exact hTP i
    · exact hTQ i
    · show (Formalism.REAL.Jm ε * T i)ᴴ * T k = 0
      rw [Matrix.conjTranspose_mul, hJH, hTJT]
    · show (Formalism.REAL.Jm ε * T i)ᴴ * (Formalism.REAL.Jm ε * T k) = 0
      rw [Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc, hJJ', hTo i k fun h => hst (h ▸ rfl)]
    · show (Formalism.REAL.Jm ε * T i)ᴴ * P = 0
      rw [Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc, hJP, hTP]
    · show (Formalism.REAL.Jm ε * T i)ᴴ * Q = 0
      rw [Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc, hJQ, Matrix.mul_neg, hTQ, neg_zero]
    · exact hPT k
    · show Pᴴ * (Formalism.REAL.Jm ε * T k) = 0
      rw [← Matrix.mul_assoc, e1, hPT]
    · exact absurd (by rw [Subsingleton.elim u v]) hst
    · exact hPQ
    · exact hQT k
    · show Qᴴ * (Formalism.REAL.Jm ε * T k) = 0
      rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, hQT, neg_zero]
    · exact hQP
    · exact absurd (by rw [Subsingleton.elim u v]) hst
  have hsumS : ∑ s, S s * (S s)ᴴ = 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    show ∑ i, T i * (T i)ᴴ + (∑ i, (Formalism.REAL.Jm ε * T i) * (Formalism.REAL.Jm ε * T i)ᴴ + (P * Pᴴ + Q * Qᴴ)) = 1
    rw [← hsum]
    simp only [Finset.sum_add_distrib, Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc]
    abel
  have hcomm : ∀ k : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ,
      Formalism.REAL.Jm ε * ∑ s, S s * k (π s) * (S s)ᴴ = (∑ s, S s * k (π s) * (S s)ᴴ) * Formalism.REAL.Jm ε := by
    intro k
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    exact levi_lemma (Formalism.REAL.Jm ε) T P Q (fun i => k (Sum.inl i)) (k (Sum.inr (Sum.inl default)))
      (k (Sum.inr (Sum.inr default))) hJJ hJP hJQ e1 e2 hJH
  obtain ⟨Φ, hΦc, hΦi, hΦu, hΦhs⟩ := GlobalTheory.T.exists_blockDiag_unitary_product_hom n ε _ _ π m S hsurj horth hcross hsumS hcomm
  have hform : ∀ x : ∀ i, Formalism.REAL.UJ (allPos (m i)), uMat (Φ x) =
      (∑ i, (T i * (show Matrix (Fin (j i)) (Fin (j i)) ℂ from uMat (x (Sum.inl i))) * (T i)ᴴ +
        Formalism.REAL.Jm ε * T i * (show Matrix (Fin (j i)) (Fin (j i)) ℂ from uMat (x (Sum.inl i))) * (T i)ᴴ * Formalism.REAL.Jm ε)) +
      P * (show Matrix (Fin (p - ∑ i, j i)) (Fin (p - ∑ i, j i)) ℂ from uMat (x (Sum.inr (Sum.inl default)))) * Pᴴ + Q * (show Matrix (Fin (q - ∑ i, j i)) (Fin (q - ∑ i, j i)) ℂ from uMat (x (Sum.inr (Sum.inr default)))) * Qᴴ := by
    intro x
    rw [hΦu]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    show ∑ i, T i * (show Matrix (Fin (j i)) (Fin (j i)) ℂ from uMat (x (Sum.inl i))) * (T i)ᴴ + (∑ i, (Formalism.REAL.Jm ε * T i) * (show Matrix (Fin (j i)) (Fin (j i)) ℂ from uMat (x (Sum.inl i))) * (Formalism.REAL.Jm ε * T i)ᴴ +
        (P * (show Matrix (Fin (p - ∑ i, j i)) (Fin (p - ∑ i, j i)) ℂ from uMat (x (Sum.inr (Sum.inl default)))) * Pᴴ + Q * (show Matrix (Fin (q - ∑ i, j i)) (Fin (q - ∑ i, j i)) ℂ from uMat (x (Sum.inr (Sum.inr default)))) * Qᴴ)) = _
    simp only [Finset.sum_add_distrib, Matrix.conjTranspose_mul, hJH, Matrix.mul_assoc]
    abel
  have hrange : Set.range Φ = maxK ε ∩ flagM ε W := by
    ext g
    rw [GlobalTheory.T.mem_maxCompact_inter_levi_iff_frame n ε a j W _ _ T P Q ⟨hTT, hTo, hTJT, hTP, hTQ, hPP, hQQ, hJP, hJQ, hsum, hmem⟩ g]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => x (Sum.inl i), x (Sum.inr (Sum.inl default)), x (Sum.inr (Sum.inr default)), hform x⟩
    · rintro ⟨k, u, v, hg⟩
      let x : ∀ i, Formalism.REAL.UJ (allPos (m i)) := fun i => match i with
        | Sum.inl i => k i
        | Sum.inr (Sum.inl _) => u
        | Sum.inr (Sum.inr _) => v
      refine ⟨x, Subtype.ext (Units.ext ?_)⟩
      show uMat (Φ x) = uMat g
      rw [hform x, hg]
  have hd : (p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2 = ∑ i, m i ^ 2 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, m, Sum.elim_inl, Sum.elim_inr]
    ring
  have hμ' : IsGaugeSub (Set.range Φ) (∑ i, m i ^ 2) μ := by
    rw [hrange, ← hd]; exact hμ
  let w : Fin a ⊕ (Unit ⊕ Unit) → ℝ := Sum.elim (fun _ => 2) (fun _ => 1)
  have hw : ∀ i, 0 < w i := by
    rintro (i | u | u) <;> norm_num [w]
  have hhs : ∀ g, Formalism.REAL.hs (uMat (Φ g) - 1) = ∑ i, w i * Formalism.REAL.hs (uMat (g i) - 1) := by
    intro g
    rw [hΦhs]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    dsimp only [π, w, m, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, two_mul, one_mul, one_mul, add_assoc]
    rfl
  rw [volume_range n ε _ m w Φ hw hΦc hΦi hhs μ hμ']
  congr 1
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, m, w, Sum.elim_inl, Sum.elim_inr, Real.one_rpow,
    mul_one]
  ring
end GlobalTheory.FlagMeas.LeviCompact
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.volume_maximalCompact_inter_isotropicFlagLevi : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∀ μ, IsGaugeSub (maxK ε ∩ flagM ε W) ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) μ → μ Set.univ = ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) * volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) := by
  first | exact @GlobalTheory.FlagMeas.LeviCompact.volume_maxK_inter_flagM | exact GlobalTheory.FlagMeas.LeviCompact.volume_maxK_inter_flagM | (intros; apply GlobalTheory.FlagMeas.LeviCompact.volume_maxK_inter_flagM <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem emb_mem {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1))
    (x : UJ (allPos p) × UJ (allPos q)) : emb e hJ x ∈ maxK ε := by
  show (uMat (emb e hJ x))ᴴ * uMat (emb e hJ x) = 1
  rw [uMat_emb, blk_ct, blk_mul, unit_allPos, unit_allPos, blk_one]
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem emb_mul {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1))
    (x y : UJ (allPos p) × UJ (allPos q)) : emb e hJ (x * y) = emb e hJ x * emb e hJ y := by
  apply Subtype.ext
  apply Units.ext
  show uMat (emb e hJ (x * y)) = uMat (emb e hJ x) * uMat (emb e hJ y)
  rw [uMat_emb, uMat_emb, uMat_emb, blk_mul]
  rfl
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
private theorem eq_of_submatrix_equiv_symm_eq (e : Fin p ⊕ Fin q ≃ Fin n) {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (h : X.submatrix e.symm e.symm = Y.submatrix e.symm e.symm) : X = Y := by
  have h' := congrArg (fun Z => Z.submatrix e e) h
  simpa [submatrix_submatrix] using h'
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem emb_surj {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1))
    (k : UJ ε) (hk : k ∈ maxK ε) : ∃ x, emb e hJ x = k := by
  have hu : (uMat k)ᴴ * uMat k = 1 := hk
  have hJk : (uMat k)ᴴ * Jm ε * uMat k = Jm ε := k.2
  have hu' : uMat k * (uMat k)ᴴ = 1 := mul_eq_one_comm.mp hu
  have hc : Jm ε * uMat k = uMat k * Jm ε := by
    calc Jm ε * uMat k = (uMat k * (uMat k)ᴴ) * Jm ε * uMat k := by rw [hu', Matrix.one_mul]
      _ = uMat k * ((uMat k)ᴴ * Jm ε * uMat k) := by simp only [Matrix.mul_assoc]
      _ = uMat k * Jm ε := by rw [hJk]
  set M := (uMat k).submatrix e e with hMdef
  have hK : uMat k = (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).submatrix e.symm e.symm := by
    rw [fromBlocks_toBlocks, hMdef, submatrix_submatrix]
    simp
  rw [hJ, hK] at hc
  unfold blk at hc
  rw [submatrix_mul_equiv, submatrix_mul_equiv] at hc
  have hc2 := eq_of_submatrix_equiv_symm_eq e hc
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hc2
  obtain ⟨-, hB, hC, -⟩ := hc2
  have hB0 : M.toBlocks₁₂ = 0 := by
    ext i j
    have h := congrFun (congrFun hB i) j
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_one, Matrix.neg_apply] at h
    simp only [Matrix.zero_apply]
    linear_combination h / 2
  have hC0 : M.toBlocks₂₁ = 0 := by
    ext i j
    have h := congrFun (congrFun hC i) j
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_one, Matrix.neg_apply] at h
    simp only [Matrix.zero_apply]
    linear_combination -h / 2
  have hK' : uMat k = blk e M.toBlocks₁₁ M.toBlocks₂₂ := by
    rw [hK, hB0, hC0]
    rfl
  have hgh := hu
  rw [hK', blk_ct, blk_mul, ← blk_one e] at hgh
  obtain ⟨hg1, hh1⟩ := blk_inj e hgh
  obtain ⟨x1, hx1⟩ := exists_allPos _ hg1
  obtain ⟨x2, hx2⟩ := exists_allPos _ hh1
  refine ⟨(x1, x2), ?_⟩
  apply Subtype.ext
  apply Units.ext
  show uMat (emb e hJ (x1, x2)) = uMat k
  rw [uMat_emb, hK']
  simp only [hx1, hx2]
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem exists_gauge_allPos (N : ℕ) : ∃ ν : Measure (UJ (allPos N)), IsFiniteMeasure ν ∧ ν.IsMulLeftInvariant ∧
    Asym ν (fun g => hs (uMat g - 1)) (N ^ 2) ∧ ν Set.univ = ENNReal.ofReal (volU N) := by
  obtain ⟨c, hc0, hc, -⟩ := GlobalTheory.GaugeConst.gauge_exists_pos_unique N (allPos N)
  have hsub := ((GlobalTheory.T.riemannianHaarGauge_whole_group N (allPos N)).1 c hc).2
  have hvol := GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq N c hc
  have hfin : Formalism.REAL.muG (allPos N) Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top, mul_zero] at hvol
    exact (volU_pos N).ne hvol
  refine ⟨ENNReal.ofReal c • Formalism.REAL.muG (allPos N), ⟨?_⟩, ⟨fun g => hsub.2.1 g trivial⟩, hsub.2.2, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  · rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hc0.le, hvol]
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem volume_maxK : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ μ, IsGaugeSub (maxK ε) (p ^ 2 + q ^ 2) μ → μ Set.univ = ENNReal.ofReal (volU p * volU q) := by
  intro n ε p q hp hq μ hμ
  obtain ⟨e, hJ⟩ := exists_equiv ε hp hq
  obtain ⟨ν₁, hf₁, hi₁, ha₁, hv₁⟩ := exists_gauge_allPos p
  obtain ⟨ν₂, hf₂, hi₂, ha₂, hv₂⟩ := exists_gauge_allPos q
  have hflag : IsIsoFlag ε (fun _ : Fin 0 => (0 : ℕ)) (fun _ : Fin 1 => (⊥ : Submodule ℂ (Fin n → ℂ))) := by
    refine ⟨rfl, fun _ _ _ => le_rfl, fun i => i.elim0, ?_⟩
    intro x hx y _
    simp only [Submodule.mem_bot] at hx
    subst hx
    simp
  obtain ⟨A, E, hA, hE, hAE, hK⟩ := (GlobalTheory.T.exists_algebras_maxCompact_and_levi_inter n ε 0 _ _ hflag p q hp hq).1
  have hmeasEmb : Measurable (emb e hJ) := (continuous_emb e hJ).measurable
  have hclosedK : IsClosed (maxK ε) := by
    have hcont : Continuous fun g : Formalism.REAL.UJ ε => (uMat g)ᴴ * uMat g :=
      continuous_uMat.matrix_conjTranspose.matrix_mul continuous_uMat
    exact isClosed_eq hcont continuous_const
  have hμ' : IsGaugeSub (maxK ε) (p ^ 2 + q ^ 2) ((ν₁.prod ν₂).map (emb e hJ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Measure.map_apply hmeasEmb hclosedK.measurableSet.compl]
      have hempty : emb e hJ ⁻¹' (maxK ε)ᶜ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact emb_mem e hJ x
      rw [hempty, measure_empty]
    · intro s hs
      obtain ⟨x0, rfl⟩ := emb_surj e hJ s hs
      have hl1 : Measurable fun g : Formalism.REAL.UJ ε => emb e hJ x0 * g := (continuous_const.mul continuous_id).measurable
      have hl2 : Measurable fun x : Formalism.REAL.UJ (allPos p) × Formalism.REAL.UJ (allPos q) => x0 * x :=
        (continuous_const.mul continuous_id).measurable
      rw [Measure.map_map hl1 hmeasEmb]
      have hcomp : (fun g => emb e hJ x0 * g) ∘ emb e hJ = emb e hJ ∘ (fun x => x0 * x) := by
        funext x
        simp [emb_mul]
      rw [hcomp, ← Measure.map_map hmeasEmb hl2, map_mul_left_eq_self]
    · have hm1 : Measurable fun g : Formalism.REAL.UJ (allPos p) => hs (uMat g - 1) := continuous_hs.measurable
      have hm2 : Measurable fun g : Formalism.REAL.UJ (allPos q) => hs (uMat g - 1) := continuous_hs.measurable
      have hP := Asym.prod ha₁ ha₂ hm1 hm2 (fun _ => hs_nonneg _) (fun _ => hs_nonneg _)
      unfold Asym at hP
      refine hP.congr fun r => ?_
      congr 1
      have hmeas : MeasurableSet {g : Formalism.REAL.UJ ε | √(hs (uMat g - 1)) ≤ r} :=
        measurableSet_le (Real.continuous_sqrt.comp continuous_hs).measurable measurable_const
      rw [Measure.map_apply hmeasEmb hmeas]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, uMat_emb, hs_blk]
  rw [hK] at hμ hμ'
  have huniq := (GlobalTheory.T.gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics n ε A _ E hA hE hAE μ hμ).2.2.1 _ hμ'
  rw [← huniq, Measure.map_apply hmeasEmb MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ,
    Measure.prod_prod, hv₁, hv₂, ← ENNReal.ofReal_mul (volU_pos p).le]
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.volume_unitaryMaximalCompact_eq_prod : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ μ, IsGaugeSub (maxK ε) (p ^ 2 + q ^ 2) μ → μ Set.univ = ENNReal.ofReal (volU p * volU q) := by
  first | exact @GlobalTheory.VolMaxK.volume_maxK | exact GlobalTheory.VolMaxK.volume_maxK | (intros; apply GlobalTheory.VolMaxK.volume_maxK <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
open Filter Topology
private theorem lintegral_indicator_mul_right {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (ν : Measure G)
    {s : Set G} (hs : MeasurableSet s) (k : G) :
    ∫⁻ l, s.indicator 1 (l * k) ∂ν = ν {l | l * k ∈ s} := by
  have h := lintegral_indicator_one (μ := ν) (measurable_mul_const k hs)
  refine Eq.trans ?_ h
  congr 1
end GlobalTheory.IwConst
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
open Filter Topology
private theorem lintegral_lintegral_mul_const {G : Type} [MeasurableSpace G] (μN μM μK : Measure G) (δ : G → ENNReal)
    (F : G → G → G → ENNReal) {β : ENNReal} (hβ : β ≠ ⊤) :
    ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, F u m k * β ∂μK ∂μM ∂μN = β * ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, F u m k ∂μK ∂μM ∂μN := by
  have h := triple_const μN μM μK δ F (V := 1) ENNReal.one_ne_top hβ
  rw [one_smul, one_mul] at h
  exact h
end GlobalTheory.IwConst
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
open Filter Topology
private theorem hs_conjTranspose_mul_mul_of_unitary {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    Formalism.REAL.hs (Uᴴ * X * U) = Formalism.REAL.hs X := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have key : ∀ Y : Matrix (Fin n) (Fin n) ℂ, ((Formalism.REAL.hs Y : ℝ) : ℂ) = (Y * Yᴴ).trace := by
    intro Y
    simp only [Formalism.REAL.hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have h1 : ((Formalism.REAL.hs (Uᴴ * X * U) : ℝ) : ℂ) = ((Formalism.REAL.hs X : ℝ) : ℂ) := by
    rw [key, key, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, hU', Matrix.mul_one]
  exact_mod_cast h1
end GlobalTheory.IwConst
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
open Filter Topology
private theorem map_mul_right_eq_of_isGaugeSub {n : ℕ} {ε : Fin n → Bool} (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    {d : ℕ} (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hE : ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0)
    (hAE : ∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E))
    (μ : Measure (Formalism.REAL.UJ ε)) (hμ : IsGaugeSub {g | uMat g - 1 ∈ A} d μ)
    (l : Formalism.REAL.UJ ε) (hl : uMat l - 1 ∈ A) (hu : (uMat l)ᴴ * uMat l = 1) :
    μ.map (fun g => g * l) = μ := by
  have huniq := (GlobalTheory.T.gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics n ε A d E hA hE hAE μ hμ).2.2.1
  have hcut : IsCut ε {g | uMat g - 1 ∈ A} E := ⟨A, hA, hE, hAE, rfl⟩
  obtain ⟨H, hH, -⟩ := hcut.subgroup
  have hlH : l ∈ H := by rw [← SetLike.mem_coe, hH]; exact hl
  have hlinv : l⁻¹ ∈ {g : Formalism.REAL.UJ ε | uMat g - 1 ∈ A} := by
    rw [← hH]; exact H.inv_mem hlH
  have hinvU : uMat l⁻¹ = (uMat l)ᴴ := by
    have h1 : uMat l⁻¹ * uMat l = 1 := by simp [uMat]
    calc uMat l⁻¹ = uMat l⁻¹ * (uMat l * (uMat l)ᴴ) := by rw [mul_eq_one_comm.mp hu, Matrix.mul_one]
      _ = (uMat l)ᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  apply huniq
  obtain ⟨h0, hinv, hlim⟩ := hμ
  have he : (fun g : Formalism.REAL.UJ ε => g * l) = ⇑(MeasurableEquiv.mulRight l) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [he, MeasurableEquiv.map_apply, ← hH]
    have hpre : ⇑(MeasurableEquiv.mulRight l) ⁻¹' (↑H)ᶜ = (↑H : Set (Formalism.REAL.UJ ε))ᶜ := by
      ext g
      simp [H.mul_mem_cancel_right hlH]
    rw [hpre, hH]
    exact h0
  · intro s hs
    rw [Measure.map_map (measurable_const_mul s) (measurable_mul_const l),
      show ((fun g => s * g) ∘ fun g => g * l) = (fun g => g * l) ∘ (fun g => s * g) by
        funext g; simp [mul_assoc],
      ← Measure.map_map (measurable_mul_const l) (measurable_const_mul s), hinv s hs]
  · refine hlim.congr (fun r => ?_)
    congr 1
    rw [he, MeasurableEquiv.map_apply]
    conv_rhs => rw [← hinv l⁻¹ hlinv]
    have he2 : (fun g : Formalism.REAL.UJ ε => l⁻¹ * g) = ⇑(MeasurableEquiv.mulLeft l⁻¹) := rfl
    rw [he2, MeasurableEquiv.map_apply]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_setOf_eq, MeasurableEquiv.coe_mulRight, MeasurableEquiv.coe_mulLeft]
    have hg : uMat (l⁻¹ * g * l) - 1 = (uMat l)ᴴ * (uMat g - 1) * uMat l := by
      rw [show uMat (l⁻¹ * g * l) = uMat l⁻¹ * uMat g * uMat l by simp [uMat], hinvU]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
    rw [hg, hs_conjTranspose_mul_mul_of_unitary _ _ hu]
end GlobalTheory.IwConst
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.IwConst
open Filter Topology
theorem iwasawa_constant : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ), (∀ i, 1 ≤ j i) → ∀ (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∀ (μN μM μK : Measure (Formalism.REAL.UJ ε)), IsGaugeSub (flagN ε W) (dimN n j) μN → IsGaugeSub (flagM ε W) ((n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2) μM → μK (maxK ε)ᶜ = 0 → μK Set.univ = 1 → (∀ k ∈ maxK ε, μK.map (fun g => k * g) = μK) → ∀ (c : ℝ) (κ : ENNReal), IsGauge ε c → (∀ φ : Formalism.REAL.UJ ε → ENNReal, Measurable φ → ∫⁻ g, φ g ∂(Formalism.REAL.muG ε) = κ * ∫⁻ u, ∫⁻ m, ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id) * ∫⁻ k, φ (u * m * k) ∂μK ∂μM ∂μN) → ENNReal.ofReal c * κ = ENNReal.ofReal (cIw p q j) := by
  intro n ε p q hp hq a j hj W hW μN μM μK hN hM hK0 hK1 hKinv c κ hc hform
  obtain ⟨hpq, hn2, hdK⟩ := GlobalTheory.T.isotropicFlag_dimension_count n ε a j W hW p q hp hq
  obtain ⟨AN, EN, hAN, hEN, hAEN, hNset⟩ := GlobalTheory.T.exists_nilpotentAlgebra_isotropicFlagUnipotentRadical n ε a j W hW
  obtain ⟨AM, EM, hAM, hEM, hAEM, hMset⟩ := GlobalTheory.T.exists_algebra_isotropicFlagSelfAdjointLevi n ε a j W hW
  obtain ⟨⟨AK, EK, hAK, hEK, hAEK, hKset⟩, ⟨AL, EL, hAL, hEL, hAEL, hLset⟩⟩ :=
    GlobalTheory.T.exists_algebras_maxCompact_and_levi_inter n ε a j W hW p q hp hq
  have cN : IsCut ε (flagN ε W) EN := ⟨AN, hAN, hEN, hAEN, hNset⟩
  have cM : IsCut ε (flagM ε W) EM := ⟨AM, hAM, hEM, hAEM, hMset⟩
  have cK : IsCut ε (maxK ε) EK := ⟨AK, hAK, hEK, hAEK, hKset⟩
  have cL : IsCut ε (maxK ε ∩ flagM ε W) EL := ⟨AL, hAL, hEL, hAEL, hLset⟩
  have hrel := GlobalTheory.T.iwasawa_lieAlgebras_relative_position n ε a j W hW _ _ _ _ EN EM EK EL cN cM cK cL
  obtain ⟨hnd, hvol⟩ := GlobalTheory.T.iwasawaGauge_definite_and_unitBody_volume n _ _ _ _ EN EM EK EL cN.isON cM.isON cK.isON cL.isON hrel hdK

  have hN' : IsGaugeSub {g | uMat g - 1 ∈ AN} (dimN n j) μN := by rw [← hNset]; exact hN
  have hM' : IsGaugeSub {g | uMat g - 1 ∈ AM} ((n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2) μM := by
    rw [← hMset]; exact hM
  have : SigmaFinite μN := (GlobalTheory.T.gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics n ε AN _ EN hAN hEN hAEN μN hN').1
  have : SigmaFinite μM := (GlobalTheory.T.gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics n ε AM _ EM hAM hEM hAEM μM hM').1
  obtain ⟨νL, hνσ, hνL⟩ := GlobalTheory.T.exists_riemannianHaar_unitaryJSubgroupOfAlgebra n ε AL _ EL hAL hEL hAEL
  have := hνσ
  have hνL' : IsGaugeSub (maxK ε ∩ flagM ε W) ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) νL := by
    rw [hLset]; exact hνL
  have : IsFiniteMeasureOnCompacts νL := (GlobalTheory.T.gaugeMeasure_matrixAlgebraSubgroup_local_asymptotics n ε AL _ EL hAL hEL hAEL νL hνL).2.1
  obtain ⟨μ0, hμ0σ, hμ0⟩ := GlobalTheory.T.exists_riemannianHaar_unitaryJSubgroupOfAlgebra n ε AK _ EK hAK hEK hAEK
  have := hμ0σ
  have hμ0' : IsGaugeSub (maxK ε) (p ^ 2 + q ^ 2) μ0 := by rw [hKset]; exact hμ0
  have hVK := GlobalTheory.T.volume_unitaryMaximalCompact_eq_prod n ε p q hp hq μ0 hμ0'
  have hVL := GlobalTheory.T.volume_maximalCompact_inter_isotropicFlagLevi n ε p q hp hq a j W hW νL hνL'

  have rK : ∀ l ∈ maxK ε, μ0.map (fun g => g * l) = μ0 := fun l hl =>
    map_mul_right_eq_of_isGaugeSub AK EK hAK hEK hAEK μ0 hμ0 l (by
      have h : l ∈ {g : Formalism.REAL.UJ ε | uMat g - 1 ∈ AK} := by rw [← hKset]; exact hl
      exact h) hl
  have rM : ∀ l ∈ maxK ε ∩ flagM ε W, μM.map (fun g => g * l) = μM := fun l hl =>
    map_mul_right_eq_of_isGaugeSub AM EM hAM hEM hAEM μM hM' l (by
      have h : l ∈ {g : Formalism.REAL.UJ ε | uMat g - 1 ∈ AM} := by rw [← hMset]; exact hl.2
      exact h) hl.1
  have rL : ∀ l ∈ maxK ε ∩ flagM ε W, νL.map (fun g => g * l) = νL := fun l hl =>
    map_mul_right_eq_of_isGaugeSub AL EL hAL hEL hAEL νL hνL l (by
      have h : l ∈ {g : Formalism.REAL.UJ ε | uMat g - 1 ∈ AL} := by rw [← hLset]; exact hl
      exact h) hl.1
  have : IsProbabilityMeasure μK := ⟨hK1⟩
  have hμ0eq := GlobalTheory.T.right_invariant_eq_smul_left_invariant_probability (Formalism.REAL.UJ ε) (maxK ε) μK μ0 hK0 hμ0'.1 hK1 hKinv rK
  rw [hVK] at hμ0eq

  have hvpos : ∀ i, 0 < volU i := volU_pos'
  have hVtop : ENNReal.ofReal (volU p * volU q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hδ := GlobalTheory.T.leviFactorInverseModulus_properties n ε a j W
  have hΓtop : volume {v | gau EN EM EK EL v ≤ 1} ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ballVol_ne_top _)) (ballVol_ne_top _)
  obtain ⟨ρ₀, hρ₀, hlimS⟩ := GlobalTheory.T.localisedIwasawaIntegral_smallBall_asymptotics n ε a j W hW _ _ _ _ EN EM EK EL cN cM cK cL.isON hnd hΓtop
    μN μM μ0 hN hM hμ0'
  have hρ : 0 < min ρ₀ (1 / 8) := lt_min hρ₀ (by norm_num)
  have hS := hlimS (min ρ₀ (1 / 8)) hρ (min_le_left _ _)
  set ρ := min ρ₀ (1 / 8) with hρdef

  obtain ⟨Fp, hFp⟩ : ∃ F : ℝ → ENNReal, F = fun r =>
      ∫⁻ u, ∫⁻ m, dlt j W m * ∫⁻ k, (hsBall ε r).indicator 1 (u * m * k) ∂μ0 ∂μM ∂μN := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ F : ℝ → ENNReal, F = fun r =>
      ∫⁻ u, ∫⁻ m, dlt j W m * ∫⁻ k, (hsBall ε r).indicator 1 (u * m * k) * (slab ε EL ρ r).indicator 1 k
        ∂μ0 ∂μM ∂μN := ⟨_, rfl⟩
  have hBtop : ∀ s, νL (hsBall ε s) ≠ ⊤ := fun s => ((isCompact_hsBall ε s).measure_lt_top).ne

  have hFmono : ∀ s r, s ≤ r → Fp s ≤ Fp r := by
    intro s r hsr
    simp only [hFp]
    refine triple_mono hN.1 hM.1 hμ0'.1 _ (fun u _ m _ k _ => ?_)
    refine Set.indicator_le_indicator_of_subset (fun g hg => ?_) (fun _ => by positivity) _
    exact (le_trans hg hsr : nrm (uMat g - 1) ≤ r)

  have hsand : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      νL (hsBall ε (r / (1 + η))) * Fp r ≤ νL Set.univ * Sp r ∧
        νL Set.univ * Sp r ≤ νL (hsBall ε ((1 + η) * r)) * Fp r := by
    intro η hη
    filter_upwards [GlobalTheory.T.slab_measure_squeeze' n ε a j W hW _ EL cL hrel.2.2.2.2.2.1 νL hνL'.1 rL ρ η hρ
      (min_le_right _ _) hη] with r hr
    have hswap := GlobalTheory.T.iwasawa_lintegral_unfold_compact_levi (Formalism.REAL.UJ ε) (flagM ε W) (maxK ε ∩ flagM ε W) μN μM μ0 νL (dlt j W)
      ((hsBall ε r).indicator 1) ((slab ε EL ρ r).indicator 1) hδ.1
      (measurable_one.indicator (measurableSet_hsBall ε r)) (measurable_one.indicator (measurableSet_slab ε EL ρ r))
      hM.1 hνL'.1 rM (fun l hl => hμ0'.2.1 l hl.1) hδ.2.1
    simp only [hSp, hFp]
    rw [hswap]
    constructor
    · rw [← lintegral_lintegral_mul_const _ _ _ _ _ (hBtop _)]
      refine triple_mono hN.1 hM.1 hμ0'.1 _ (fun u hu m hm k hk => ?_)
      by_cases hmem : u * m * k ∈ hsBall ε r
      · rw [Set.indicator_of_mem hmem, lintegral_indicator_mul_right νL (measurableSet_slab ε EL ρ r) k]
        simp only [Pi.one_apply, one_mul]
        exact (hr u hu m hm k hk hmem).1
      · simp [hmem]
    · rw [← lintegral_lintegral_mul_const _ _ _ _ _ (hBtop _)]
      refine triple_mono hN.1 hM.1 hμ0'.1 _ (fun u hu m hm k hk => ?_)
      by_cases hmem : u * m * k ∈ hsBall ε r
      · rw [Set.indicator_of_mem hmem, lintegral_indicator_mul_right νL (measurableSet_slab ε EL ρ r) k]
        simp only [Pi.one_apply, one_mul]
        exact (hr u hu m hm k hk hmem).2
      · simp [hmem]

  have hf : Tendsto (fun r : ℝ => ENNReal.ofReal c * Formalism.REAL.muG ε (hsBall ε r) / ENNReal.ofReal (r ^ (n ^ 2)))
      (𝓝[>] 0) (𝓝 (ballVol (n ^ 2))) := by
    have h3 := ((GlobalTheory.T.riemannianHaarGauge_whole_group n ε).1 c hc).2.2.2
    refine h3.congr (fun r => ?_)
    rw [Measure.smul_apply, smul_eq_mul]
    rfl
  have hg : Tendsto (fun r : ℝ => νL (hsBall ε r) /
      ENNReal.ofReal (r ^ ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2))) (𝓝[>] 0)
      (𝓝 (ballVol ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2))) := hνL'.2.2
  have hFK : ∀ r, Fp r = ENNReal.ofReal (volU p * volU q) *
      ∫⁻ u, ∫⁻ m, ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id) *
        ∫⁻ k, (hsBall ε r).indicator 1 (u * m * k) ∂μK ∂μM ∂μN := by
    intro r
    have h := triple_const μN μM μK (dlt j W) (fun u m k => (hsBall ε r).indicator 1 (u * m * k)) hVtop
      ENNReal.one_ne_top
    simp only [mul_one] at h
    simp only [hFp]
    rw [hμ0eq, h]
    rfl
  have hmuG : ∀ r, Formalism.REAL.muG ε (hsBall ε r) = κ *
      ∫⁻ u, ∫⁻ m, ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id) *
        ∫⁻ k, (hsBall ε r).indicator 1 (u * m * k) ∂μK ∂μM ∂μN := by
    intro r
    rw [← hform _ (measurable_one.indicator (measurableSet_hsBall ε r)), lintegral_indicator_one
      (measurableSet_hsBall ε r)]
  have hb : Tendsto (fun r : ℝ => ENNReal.ofReal c * κ * (Fp r * νL (hsBall ε r)) /
      ENNReal.ofReal (r ^ (n ^ 2 + ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (volU p * volU q) * (ballVol (n ^ 2) *
        ballVol ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2)))) := by
    refine (tendsto_mul_balls hVtop hf hg).congr (fun r => ?_)
    rw [hFK, hmuG]
    congr 1
    ring
  have hvtop : ENNReal.ofReal (volU p * volU q) * (ballVol (n ^ 2) *
      ballVol ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top hVtop (ENNReal.mul_ne_top (ballVol_ne_top _) (ballVol_ne_top _))
  have hF := GlobalTheory.T.tendsto_small_ball_density_of_squeeze (fun r => ENNReal.ofReal c * κ * (νL Set.univ * Sp r)) _ _ hvtop (fun η hη => by
    refine ⟨fun r => ENNReal.ofReal c * κ * (Fp r * νL (hsBall ε r)), hb, ?_⟩
    have h1η : (1 : ENNReal) ≤ ENNReal.ofReal (1 + η) := ENNReal.one_le_ofReal.mpr (by linarith)
    filter_upwards [hsand η hη, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    constructor
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1η)
      show ENNReal.ofReal c * κ * (Fp (r / (1 + η)) * νL (hsBall ε (r / (1 + η)))) ≤
        ENNReal.ofReal c * κ * (νL Set.univ * Sp r)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Fp (r / (1 + η)) * νL (hsBall ε (r / (1 + η))) ≤ Fp r * νL (hsBall ε (r / (1 + η))) :=
            mul_le_mul_of_nonneg_right (hFmono _ _ (div_le_self hr0'.le (by linarith))) (by positivity)
        _ = νL (hsBall ε (r / (1 + η))) * Fp r := mul_comm _ _
        _ ≤ νL Set.univ * Sp r := hr.1
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1η)
      show ENNReal.ofReal c * κ * (νL Set.univ * Sp r) ≤
        ENNReal.ofReal c * κ * (Fp ((1 + η) * r) * νL (hsBall ε ((1 + η) * r)))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc νL Set.univ * Sp r ≤ νL (hsBall ε ((1 + η) * r)) * Fp r := hr.2
        _ ≤ νL (hsBall ε ((1 + η) * r)) * Fp ((1 + η) * r) :=
            mul_le_mul_of_nonneg_left (hFmono _ _ (by nlinarith)) (by positivity)
        _ = Fp ((1 + η) * r) * νL (hsBall ε ((1 + η) * r)) := mul_comm _ _)

  have hexp : dimN n j + ((n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2 + (p ^ 2 + q ^ 2)) =
      n ^ 2 + ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) := by
    rw [hdK, hn2]; ring
  have hΓ0 : volume {v | gau EN EM EK EL v ≤ 1} ≠ 0 := by
    rw [hvol]
    refine mul_ne_zero (mul_ne_zero ?_ (ballVol_ne_zero _)) (ballVol_ne_zero _)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hF2 : Tendsto (fun r => ENNReal.ofReal c * κ * (νL Set.univ * Sp r) /
      ENNReal.ofReal (r ^ (n ^ 2 + ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal c * κ * νL Set.univ * volume {v | gau EN EM EK EL v ≤ 1})) := by
    rw [← hexp]
    refine (ENNReal.Tendsto.const_mul hS (Or.inl hΓ0)).congr (fun r => ?_)
    simp only [hSp]
    rw [mul_div_assoc, mul_div_assoc, mul_assoc]
  have heq := tendsto_nhds_unique hF2 hF

  rw [hvol, hVL, ← hn2] at heq
  have hB0 : ballVol (n ^ 2) * ballVol ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) ≠ 0 :=
    mul_ne_zero (ballVol_ne_zero _) (ballVol_ne_zero _)
  have hBt : ballVol (n ^ 2) * ballVol ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ballVol_ne_top _) (ballVol_ne_top _)
  have hAL : 0 < (∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) * volU (p - ∑ i, j i) *
      volU (q - ∑ i, j i) :=
    mul_pos (mul_pos (Finset.prod_pos fun i _ => mul_pos (hvpos _) (by positivity)) (hvpos _)) (hvpos _)
  have hT : (0 : ℝ) < (2 : ℝ) ^ ((dimN n j : ℝ) / 2) := by positivity
  have heq2 : ENNReal.ofReal c * κ * (ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) *
      volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) * ENNReal.ofReal ((2 : ℝ) ^ ((dimN n j : ℝ) / 2))) =
      ENNReal.ofReal (volU p * volU q) := by
    refine (ENNReal.mul_left_inj hB0 hBt).mp ?_
    rw [← heq]
    ring
  have hc0 : 0 ≤ cIw p q j := by
    unfold cIw
    exact (div_pos (mul_pos (by positivity) (mul_pos (hvpos p) (hvpos q))) hAL).le
  have hcIw : ENNReal.ofReal (cIw p q j) * (ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) *
      volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) * ENNReal.ofReal ((2 : ℝ) ^ ((dimN n j : ℝ) / 2))) =
      ENNReal.ofReal (volU p * volU q) := by
    rw [← ENNReal.ofReal_mul hAL.le, ← ENNReal.ofReal_mul hc0]
    congr 1
    have h2 : (2 : ℝ) ^ (-((dimN n j : ℝ) / 2)) * (2 : ℝ) ^ ((dimN n j : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    unfold cIw
    rw [hpq]
    rw [show ∀ x y z w : ℝ, x * y / z * (z * w) = x * w * y * (z / z) by intros; ring, div_self hAL.ne', h2]
    ring
  have hne0 : ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) *
      volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) * ENNReal.ofReal ((2 : ℝ) ^ ((dimN n j : ℝ) / 2)) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hAL).ne' (ENNReal.ofReal_pos.mpr hT).ne'
  have hnet : ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) *
      volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) * ENNReal.ofReal ((2 : ℝ) ^ ((dimN n j : ℝ) / 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (ENNReal.mul_left_inj hne0 hnet).mp (heq2.trans hcIw.symm)
end GlobalTheory.IwConst
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.iwasawa_integration_formula_constant : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ), (∀ i, 1 ≤ j i) → ∀ (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∀ (μN μM μK : Measure (Formalism.REAL.UJ ε)), IsGaugeSub (flagN ε W) (dimN n j) μN → IsGaugeSub (flagM ε W) ((n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2) μM → μK (maxK ε)ᶜ = 0 → μK Set.univ = 1 → (∀ k ∈ maxK ε, μK.map (fun g => k * g) = μK) → ∀ (c : ℝ) (κ : ENNReal), IsGauge ε c → (∀ φ : Formalism.REAL.UJ ε → ENNReal, Measurable φ → ∫⁻ g, φ g ∂(Formalism.REAL.muG ε) = κ * ∫⁻ u, ∫⁻ m, ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id) * ∫⁻ k, φ (u * m * k) ∂μK ∂μM ∂μN) → ENNReal.ofReal c * κ = ENNReal.ofReal (cIw p q j) := by
  first | exact @GlobalTheory.IwConst.iwasawa_constant | exact GlobalTheory.IwConst.iwasawa_constant | (intros; apply GlobalTheory.IwConst.iwasawa_constant <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem iwasawaFormula : IwasawaFormula := by
  intro n ε p q hp hq a j hj W hW c μN μM μK hc hN hM hK0 hK1 hKinv φ hφ
  obtain ⟨κ, -, -, hκ⟩ := GlobalTheory.T.iwasawa_integration_formula_up_to_constant n ε p q hp hq a j hj W hW μN μM μK hN hM hK0 hK1 hKinv
  have hconst := GlobalTheory.T.iwasawa_integration_formula_constant n ε p q hp hq a j hj W hW μN μM μK hN hM hK0 hK1 hKinv c κ hc hκ
  rw [hκ φ hφ, ← mul_assoc, hconst]
end GlobalTheory.FlagMeas
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitary_iwasawa_integration_formula_real_place : IwasawaFormula := by
  first | exact @GlobalTheory.FlagMeas.iwasawaFormula | exact GlobalTheory.FlagMeas.iwasawaFormula | (intros; apply GlobalTheory.FlagMeas.iwasawaFormula <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
namespace GlobalTheory.FlagBase.OneClass
theorem bound : ∀ (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (Λ : ∀ i, Submodule (𝓞 I.E) (Fin (j i) → I.E)) (x₀ : I₀.Gf) (T T' : ∀ i, Matrix (Fin I.n) (Fin (j i)) I.E) (T₀ : Matrix (Fin I.n) (Fin I₀.n) I.E), (∀ i, 1 ≤ j i) → IsAdapted I I₀ e xf j S Λ x₀ T T' T₀ → ∀ (p q : ℕ), HasSig I p q → ∀ (c : InfinitePlace I.F → ℝ) (c₀ : InfinitePlace I₀.F → ℝ), IsGaugeAll I c → IsGaugeAll I₀ c₀ → ∀ B : Set (Fin a → ℝ), MeasurableSet B → B ⊆ simplexH a → ENNReal.ofReal (∏ v, c v) * covol (flagGroup I xf S) (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) {g | sizesAt I xf S g ∈ B} ≤ ENNReal.ofReal (cIw p q j ^ I.f * (2 * Formalism.HermitianLatticesTheory.vInv I.E) ^ ((I.f : ℝ) * dimN I.n j / 2)) * (∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * slabVol I.E (j i) (Λ i)) * (ENNReal.ofReal (∏ v, c₀ v) * covol (latGroup I₀ x₀) (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) Set.univ) * ∫⁻ τ in B, ENNReal.ofReal (dens I.n I.f j τ) := by
  intro I I₀ e xf a j S Λ x₀ T T' T₀ hj had p q hsig c c₀ hc hc₀ B hB hBs
  by_cases hA : {g | sizesAt I xf S g ∈ B} = ∅
  · have : covol (flagGroup I xf S) (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) {g | sizesAt I xf S g ∈ B} = 0 := by
      rw [hA]
      refine le_antisymm (iInf_le_of_le ∅ (iInf_le_of_le MeasurableSet.empty (iInf_le_of_le (by simp) ?_))) zero_le
      simp
    rw [this, mul_zero]
    exact zero_le
  obtain ⟨g₀, hg₀⟩ := Set.nonempty_iff_ne_empty.2 hA
  have hsat := GlobalTheory.T.isSaturatedIsotropicFlag_of_adaptedBasis I I₀ e xf a j S Λ x₀ T T' T₀ hj had
  have hiso := GlobalTheory.T.isTotallyIsotropicFlag_complexified_saturatedFlag I _ a j S hsat
  obtain ⟨-, hrd, hrd1, hf, hcard, -⟩ := GlobalTheory.T.autInst_degree_rootDiscriminant_rank I
  have hf0 : I.f ≠ 0 := by omega
  have hex := fun v => GlobalTheory.T.exists_gauge_measures_isotropicFlag_parabolic I.n (I.ε v) a j _ hj (hiso v)
  choose μN hσN hμN using fun v => (hex v).1
  choose μM hσM hμM using fun v => (hex v).2.1
  choose μK hK0 hK1 hKl using fun v => (hex v).2.2
  haveI : ∀ v, IsProbabilityMeasure (μK v) := fun v => ⟨hK1 v⟩
  have hgN := fun v => GlobalTheory.T.isotropicFlagUnipotentRadical_closed_subgroup_keeps I.n (I.ε v) a j _ (hiso v)
  have hgM := fun v => GlobalTheory.T.isotropicFlagLevi_maxCompact_closed_subgroups I.n (I.ε v) a (flagAt I S v)
  choose N hN using fun v => (hgN v).1
  choose M hM using fun v => (hgM v).1
  choose K hK using fun v => (hgM v).2.2.1
  have mN : ∀ x : I.Ginf, x ∈ Subgroup.pi Set.univ N ↔ ∀ v, x v ∈ flagN (I.ε v) (flagAt I S v) := fun x => by
    simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff, ← hN, SetLike.mem_coe]
  have mM : ∀ x : I.Ginf, x ∈ Subgroup.pi Set.univ M ↔ ∀ v, x v ∈ flagM (I.ε v) (flagAt I S v) := fun x => by
    simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff, ← hM, SetLike.mem_coe]
  have mK : ∀ x : I.Ginf, x ∈ Subgroup.pi Set.univ K ↔ ∀ v, x v ∈ maxK (I.ε v) := fun x => by
    simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff, ← hK, SetLike.mem_coe]
  haveI : ∀ v, PolishSpace (Formalism.REAL.UJ (I.ε v)) := fun v => by
    haveI : PolishSpace (Matrix (Fin I.n) (Fin I.n) ℂ) := inferInstanceAs (PolishSpace (Fin I.n → Fin I.n → ℂ))
    exact (Formalism.REAL.isClosedEmbeddingMatrix I.n (I.ε v)).1.polishSpace
  have hiw := fun v => GlobalTheory.T.iwasawa_decomposition_unitary_isotropicFlag I.n (I.ε v) a j _ (hiso v)
  have hdec : ∀ g : I.Ginf, ∃ u ∈ Subgroup.pi Set.univ N, ∃ m ∈ Subgroup.pi Set.univ M,
      ∃ k ∈ Subgroup.pi Set.univ K, g = u * m * k := by
    intro g
    choose u hu m hm k hk he using fun v => (hiw v).1 (g v)
    exact ⟨u, (mN _).2 hu, m, (mM _).2 hm, k, (mK _).2 hk, funext he⟩
  have hmove : ∀ u ∈ Subgroup.pi Set.univ N, ∀ m ∈ Subgroup.pi Set.univ M, ∀ k ∈ Subgroup.pi Set.univ K, ∀ i,
      sizesAt I xf S (u * m * k) i ^ I.f = sizesAt I xf S 1 i ^ I.f * ∏ v, locSize j (flagAt I S v) (uMat (m v)) i :=
    fun u hu m hm k hk i => GlobalTheory.T.gradedPieceSizes_unipotent_levi_compact_move I xf a j hj S hsat u m k ((mN _).1 hu) ((mM _).1 hm) ((mK _).1 hk) i
  have hs0 : ∀ g i, 0 ≤ sizesAt I xf S g i := fun g i => size_nonneg I _ _ _
  have hm1 : ∀ m ∈ Subgroup.pi Set.univ M, ∀ i,
      sizesAt I xf S m i ^ I.f = sizesAt I xf S 1 i ^ I.f * ∏ v, locSize j (flagAt I S v) (uMat (m v)) i := by
    intro m hm i
    simpa using hmove 1 (one_mem _) m hm 1 (one_mem _) i
  have hs1 : ∀ i, 0 < sizesAt I xf S 1 i := by
    intro i
    obtain ⟨u, hu, m, hm, k, hk, rfl⟩ := hdec g₀
    refine (hs0 1 i).lt_of_ne' fun h0 => ?_
    have h := hmove u hu m hm k hk i
    rw [h0, zero_pow hf0, zero_mul] at h
    exact ((hBs hg₀).2 i).1.ne' (pow_eq_zero_iff hf0 |>.1 h)
  let s : I.Ginf → Fin a → ℝ := fun m i =>
    (sizesAt I xf S 1 i ^ I.f * ∏ v, locSize j (flagAt I S v) (uMat (m v)) i) ^ ((I.f : ℝ)⁻¹)
  have hloc : ∀ v, Measurable fun (g : Formalism.REAL.UJ (I.ε v)) (i : Fin a) => locSize j (flagAt I S v) (uMat g) i :=
    fun v => measurable_pi_iff.2 fun i => GlobalTheory.T.measurable_flagLocalSizes_unitary _ _ _ _ _ i
  have hsm : Measurable s := measurable_pi_iff.2 fun i =>
    (measurable_const.mul (Finset.measurable_prod _ fun v _ =>
      (GlobalTheory.T.measurable_flagLocalSizes_unitary _ _ _ _ _ i).comp (measurable_pi_apply v))).pow_const _
  have hs : ∀ u ∈ Subgroup.pi Set.univ N, ∀ m ∈ Subgroup.pi Set.univ M, ∀ k ∈ Subgroup.pi Set.univ K,
      s m = sizesAt I xf S (u * m * k) := by
    intro u hu m hm k hk
    funext i
    simp only [s]
    rw [← hmove u hu m hm k hk i, Real.pow_rpow_inv_natCast (hs0 _ i) hf0]
  have hsM : ∀ m ∈ Subgroup.pi Set.univ M, s m = sizesAt I xf S m := fun m hm => by
    simpa using hs 1 (one_mem _) m hm 1 (one_mem _)
  let δ : ∀ v, Formalism.REAL.UJ (I.ε v) → ENNReal := fun v m =>
    ENNReal.ofReal (layerProd I.n 1 j (locSize j (flagAt I S v) (uMat m)) id)
  have hδ : ∀ v, Measurable (δ v) := fun v => ((measurable_layerProd I.n 1 j).comp (hloc v)).ennreal_ofReal
  have hL1 := layerProd_pos I.n I.f j hs1
  have htδ : ∀ m ∈ Subgroup.pi Set.univ M, ENNReal.ofReal (layerProd I.n I.f j (sizesAt I xf S 1) id) *
      ∏ v, δ v (m v) = ENNReal.ofReal (layerProd I.n I.f j (sizesAt I xf S m) id) := by
    intro m hm
    rw [GlobalTheory.T.flagLayerProductMeasure_mul_prod_local _ I.n I.f a j _ _ (fun v => locSize j (flagAt I S v) (uMat (m v))) (hm1 m hm),
      ENNReal.ofReal_mul hL1.le,
      ENNReal.ofReal_prod_of_nonneg fun v _ => layerProd_nonneg _ _ _ (locSize_nonneg _ _ _)]
  have ht0 : ENNReal.ofReal (layerProd I.n I.f j (sizesAt I xf S 1) id) ≠ 0 := by simpa using hL1
  have hcp := fun v => gauge_pos (hc v)
  have hIw := SatModel.cIw_pos p q j
  have hR : 0 < (2 * Formalism.HermitianLatticesTheory.vInv I.E) ^ ((I.f : ℝ) * dimN I.n j / 2) :=
    Real.rpow_pos_of_pos (by rw [hrd]; linarith) _
  let F : (Fin a → ℝ) → ENNReal := B.indicator fun τ => ENNReal.ofReal (layerProd I.n I.f j τ id)
  have hF : Measurable F := (measurable_layerProd I.n I.f j).ennreal_ofReal.indicator hB
  have hform := GlobalTheory.T.iwasawaNMKIntegration_pi_product _ (fun v => Formalism.REAL.UJ (I.ε v)) (fun v => Formalism.REAL.muG (I.ε v)) μN μM μK
    (fun v => ENNReal.ofReal (c v)) (fun _ => ENNReal.ofReal (cIw p q j)) δ (fun v => by simpa using hcp v)
    (fun v => ENNReal.ofReal_ne_top) hδ (fun v φ hφ => GlobalTheory.T.unitary_iwasawa_integration_formula_real_place I.n (I.ε v) p q (hsig v).1 (hsig v).2 a j hj _
      (hiso v) (c v) (μN v) (μM v) (μK v) (hc v) (hμN v) (hμM v) (hK0 v) (hK1 v) (hKl v) φ hφ)
  rw [← ENNReal.ofReal_prod_of_nonneg fun v _ => (hcp v).le, Finset.prod_const, Finset.card_univ, hcard,
    ← ENNReal.ofReal_pow hIw.le] at hform
  have hrad := GlobalTheory.T.unipotentRadical_integral_points_covolume I xf a j hj S hsat μN hμN
  rw [ENNReal.ofReal_mul hR.le] at hrad
  have hlevi := GlobalTheory.T.levi_factor_integral_mod_integral_points_le I I₀ e xf a j S Λ x₀ T T' T₀ hj had μM c₀ hμM hc₀ F hF
  have eN : {g : I.Ginf | ∀ v, g v ∈ flagN (I.ε v) (flagAt I S v)} =
      ((Subgroup.pi Set.univ N : Subgroup I.Ginf) : Set I.Ginf) := Set.ext fun x => (mN x).symm
  have eM : {g : I.Ginf | ∀ v, g v ∈ flagM (I.ε v) (flagAt I S v)} =
      ((Subgroup.pi Set.univ M : Subgroup I.Ginf) : Set I.Ginf) := Set.ext fun x => (mM x).symm
  rw [eN] at hrad
  rw [eM] at hlevi
  have hmain := covol_le (G := I.Ginf) (Subgroup.pi Set.univ N) (Subgroup.pi Set.univ M) (Subgroup.pi Set.univ K)
    (isClosed_set_pi fun v _ => (show IsClosed (N v : Set (Formalism.REAL.UJ (I.ε v))) by
      rw [hN]; exact (hgN v).2.1))
    (isClosed_set_pi fun v _ => (show IsClosed (M v : Set (Formalism.REAL.UJ (I.ε v))) by
      rw [hM]; exact (hgM v).2.1))
    (isClosed_set_pi fun v _ => (show IsClosed (K v : Set (Formalism.REAL.UJ (I.ε v))) by
      rw [hK]; exact (hgM v).2.2.2.1))
    (fun m hm u hu => (mN _).2 fun v => (hgM v).2.2.2.2 _ ((mM _).1 hm v) _ ((mN _).1 hu v))
    (fun u hu m hm h => funext fun v => (hiw v).2 _ ((mN _).1 hu v) _ ((mM _).1 hm v) ((mK _).1 h v)) hdec
    (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) (Measure.pi μN) (Measure.pi μM) (Measure.pi μK)
    (fun m => ∏ v, δ v (m v)) (fun m => F (sizesAt I xf S m))
    (Finset.measurable_prod _ fun v _ => (hδ v).comp (measurable_pi_apply v))
    (pi_compl _ _ fun v => by rw [hN]; exact (hμN v).1) (pi_compl _ _ fun v => by rw [hM]; exact (hμM v).1)
    (pi_compl _ _ fun v => by rw [hK]; exact hK0 v) measure_univ
    (fun l hl => (measurePreserving_pi μM μM (f := fun v g => g * l v) fun v => ⟨measurable_mul_const _,
      GlobalTheory.T.isRiemannianHaarOnSubgroup_map_mul_right_unitary I.n (I.ε v) (M v) _ (μM v) (by rw [hM]; exact (hgM v).2.1) (by rw [hM]; exact hμM v) (l v)
        (hl.2 v trivial) ((mK _).1 hl.1 v)⟩).map_eq)
    (fun l hl m hm => by
      refine (ENNReal.mul_right_inj ht0 ENNReal.ofReal_ne_top).1 ?_
      rw [htδ _ hm, htδ _ (mul_mem hm hl.2), ← hsM m hm, hs 1 (one_mem _) m hm l hl.1, one_mul])
    _ _ _ _ (by simpa using pow_pos hIw _) ENNReal.ofReal_ne_top (by simpa using hR) ENNReal.ofReal_ne_top ht0
    ENNReal.ofReal_ne_top hform (flagGroup I xf S)
    {g : I.Ginf | ∃ γ ∈ I.GFset, γ.1 = g ∧ xf⁻¹ * γ.2 * xf ∈ I.Kset ∧ ∀ v, g v ∈ flagN (I.ε v) (flagAt I S v)}
    (leviGroup I xf S) {g | sizesAt I xf S g ∈ B} (s ⁻¹' B)
    (hsm hB) (GlobalTheory.T.flagLatticeStabiliserRealGroup_mul_mem I xf a S)
    (fun x ⟨γ, h1, h2, h3, h4⟩ => ⟨⟨γ, h1, h2, h3⟩, fun v => (hgN v).2.2 _ (h4 v)⟩)
    (fun m ⟨h1, g, hg, u, hu, h2⟩ => ⟨(mM _).2 h1, g, hg, u, (mN _).2 hu, h2⟩)
    (fun x ⟨γ, h1, h2, h3, h4⟩ => (mN _).2 h4)
    (fun γ hγ g hg => by
      rw [Set.mem_setOf_eq, GlobalTheory.T.flagGradedPieceSizes_stabiliser_mul I xf a j S hsat γ hγ g]
      exact hg)
    (fun u hu m hm k hk h => by
      rw [Set.mem_preimage, hs u hu m hm k hk]
      exact h)
    (fun m hm hZ => by
      rw [Set.mem_preimage, hsM m hm] at hZ
      rw [htδ m hm]
      simp only [F, Set.indicator_of_mem hZ, le_refl]) hrad
  have hint : ∫⁻ τ in {τ : Fin a → ℝ | ∀ i, 0 < τ i}, F τ * ENNReal.ofReal (∏ i, 2 * (I.f : ℝ) * j i / τ i) ≤
      ∫⁻ τ in B, ENNReal.ofReal (dens I.n I.f j τ) := by
    rw [← lintegral_indicator hB]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun τ => ?_)
    by_cases hτ : τ ∈ B
    · simp only [F, Set.indicator_of_mem hτ, FlagMeas.dens]
      rw [ENNReal.ofReal_mul (layerProd_pos _ _ _ fun i => ((hBs hτ).2 i).1).le]
    · simp only [F, Set.indicator_of_notMem hτ, zero_mul, le_refl]
  refine hmain.trans ?_
  rw [ENNReal.ofReal_mul (pow_pos hIw _).le, mul_assoc _ (∏ i, _), mul_assoc _ (_ * _) (∫⁻ τ in B, _)]
  gcongr
  refine hlevi.trans ?_
  gcongr
end GlobalTheory.FlagBase.OneClass
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000
theorem solution : ∀ (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (Λ : ∀ i, Submodule (𝓞 I.E) (Fin (j i) → I.E)) (x₀ : I₀.Gf) (T T' : ∀ i, Matrix (Fin I.n) (Fin (j i)) I.E) (T₀ : Matrix (Fin I.n) (Fin I₀.n) I.E), (∀ i, 1 ≤ j i) → IsAdapted I I₀ e xf j S Λ x₀ T T' T₀ → ∀ (p q : ℕ), HasSig I p q → ∀ (c : InfinitePlace I.F → ℝ) (c₀ : InfinitePlace I₀.F → ℝ), IsGaugeAll I c → IsGaugeAll I₀ c₀ → ∀ B : Set (Fin a → ℝ), MeasurableSet B → B ⊆ simplexH a → ENNReal.ofReal (∏ v, c v) * covol (flagGroup I xf S) (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) {g | sizesAt I xf S g ∈ B} ≤ ENNReal.ofReal (cIw p q j ^ I.f * (2 * Formalism.HermitianLatticesTheory.vInv I.E) ^ ((I.f : ℝ) * dimN I.n j / 2)) * (∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * slabVol I.E (j i) (Λ i)) * (ENNReal.ofReal (∏ v, c₀ v) * covol (latGroup I₀ x₀) (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) Set.univ) * ∫⁻ τ in B, ENNReal.ofReal (dens I.n I.f j τ) := by
  first | exact @GlobalTheory.FlagBase.OneClass.bound | exact GlobalTheory.FlagBase.OneClass.bound | (intros; apply GlobalTheory.FlagBase.OneClass.bound <;> assumption)
