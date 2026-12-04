-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.short_vector_sublattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:43.372253+00:00
-- url     : https://prove2.me/submissions/85cb7c8e-666d-4e27-989b-9398b577398b

import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_b3.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_T8m
import Definitions.hex_5b.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MinkowskiSubmoduleShortVector
import Theorems.hex_2a.hex_00.Thm_Formalism_L2_SG_Pf_Tau_coord_linear_comb
import Theorems.hex_35.hex_63.Thm_Formalism_L2_SG_Pf_Tau_gramV_eq_conjTranspose_t8C_mul_t8C
import Theorems.hex_f0.hex_6a.Thm_Formalism_L2_SG_Pf_Tau_coord_matrix_mulVec_injective
import Theorems.hex_d4.hex_3c.Thm_Formalism_L2_SG_Pf_Tau_linearComb_apply
import Theorems.hex_29.hex_ba.Thm_Formalism_L2_SG_Pf_Tau_linear_comb_injective
import Theorems.hex_22.hex_20.Thm_Formalism_L2_SG_Pf_Tau_linearComb_single
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_af.hex_0c.Thm_Formalism_L2_SG_Pf_Tau_blockTransform_injective
import Theorems.hex_b3.hex_bb.Thm_Formalism_L2_SG_Pf_Tau_blockTransform_norm_sq
import Theorems.hex_46.hex_71.Thm_Formalism_L2_SG_Pf_Tau_covolume_blockBasis
import Theorems.hex_86.hex_35.Thm_Formalism_L2_SG_Pf_Tau_gram_factor_invertible
import Theorems.hex_a4.hex_ee.Thm_Formalism_L2_SG_Pf_Tau_integral_covolume_pos
import Theorems.hex_e7.hex_79.Thm_Formalism_L2_SG_Pf_Tau_map_integral_vectors_span
import Theorems.hex_4b.hex_89.Thm_Formalism_L2_SG_Pf_Tau_mem_integral_vectors
import Theorems.hex_1e.hex_08.Thm_Formalism_L2_SG_Pf_Tau_norm_sq_eq_of_gram_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (I : AutInst) (h1 : LatticeFinitelyGenerated) (h2 : ExistsBoundedBasis) (x : I.GA) (s : Sub I x) (C : ℝ)
    (hC : ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * I.f * s.j)))) [DiscreteTopology L] [IsZLattice ℝ L],
      ∃ u ∈ L, u ≠ 0 ∧ ‖u‖ ^ 2 ≤ C * ZLattice.covolume L ^ ((2 : ℝ) / ((2 * I.f * s.j : ℕ) : ℝ))) :
    ∃ u ∈ s.B, u ≠ 0 ∧ ∑ v, ∑ i, ‖coordV I x v u i‖ ^ 2 ≤
      C * t8K I s.j ^ ((2 : ℝ) / ((2 * I.f * s.j : ℕ) : ℝ)) * size I s ^ 2 := by

  choose R hR hRdet using fun v => gram_factor_invertible (t8C I x v s.b) (coord_matrix_mulVec_injective I x v s.b s.b_ind)
  have hgram : ∀ v, (gramV I x v s.b).det.re = Complex.normSq (R v).det := by
    intro v
    rw [gramV_eq_conjTranspose_t8C_mul_t8C, hR v, Matrix.det_mul, Matrix.det_conjTranspose,
      ← Complex.ofReal_re (Complex.normSq (R v).det), Complex.normSq_eq_conj_mul_self]
    rfl

  set P : Submodule (𝓞 I.E) (Fin I.n → I.E) := Submodule.span (𝓞 I.E) (Set.range s.b) with hP
  have hfin : Finite (s.B ⧸ P.comap s.B.subtype) := by
    obtain ⟨M, hMfg, hM⟩ := h1 I x
    refine h2 I.E I.n s.j M s.B s.b hMfg ?_ s.b_ind s.b_mem s.B_span
    intro u hu
    rw [← SetLike.mem_coe, hM]
    exact s.B_lat hu
  set N : ℕ := Nat.card (s.B ⧸ P.comap s.B.subtype) with hN
  have hN0 : 0 < N := Nat.card_pos

  set lin := linearCombinationOfRows s.b with hlin
  have hlinj : Function.Injective lin := linear_comb_injective s.b s.b_ind
  set Bp : AddSubgroup (Fin s.j → I.E) := s.B.toAddSubgroup.comap lin with hBp
  set Op : AddSubgroup (Fin s.j → I.E) := (t8O I s.j).toAddSubgroup with hOp
  have hgen : ∀ p : Σ _ : Fin s.j, Free.ChooseBasisIndex ℤ (𝓞 I.E),
      lin (Pi.single p.1 (integralBasis I.E p.2)) = (RingOfIntegers.basis I.E p.2) • s.b p.1 := by
    intro p
    rw [hlin, linearComb_single, integralBasis_apply, algebraMap_smul]
  have hOB : Op ≤ Bp := by
    intro y hy
    change lin y ∈ s.B
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      rw [hgen]
      exact s.B.smul_mem _ (s.b_mem p.1)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact s.B.add_mem hy hz
    | smul c y _ hy => rw [map_zsmul]; exact s.B.toAddSubgroup.zsmul_mem hy c
  have hmapO : Op.map lin = P.toAddSubgroup := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      change lin a ∈ P
      induction ha using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        rw [hgen]
        exact P.smul_mem _ (Submodule.subset_span ⟨p.1, rfl⟩)
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact P.add_mem hy hz
      | smul c y _ hy => rw [map_zsmul]; exact P.toAddSubgroup.zsmul_mem hy c
    · intro hy
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 I.E)).1 (show y ∈ P from hy)
      refine ⟨fun k => (c k : I.E), mem_integral_vectors I s.j _ fun k => ⟨c k, rfl⟩, ?_⟩
      rw [hlin, linearComb_apply, ← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact algebraMap_smul I.E (c k) (s.b k)
  have hmapB : Bp.map lin = s.B.toAddSubgroup := by
    refine AddSubgroup.map_comap_eq_self ?_
    intro u hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun I.E).1 (s.B_span hu)
    exact ⟨c, hc⟩
  have hrel : Op.relIndex Bp = N := by
    rw [← AddSubgroup.relIndex_map_map_of_injective Op Bp hlinj, hmapO, hmapB, hN]
    rfl

  have hRdet' : ∀ v, (R v).det ≠ 0 := hRdet
  set Θ := t8Th R with hΘ
  have hΘinj : Function.Injective Θ := blockTransform_injective R hRdet'
  set L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * I.f * s.j))) :=
    Submodule.span ℤ (Set.range (blockBasis R hRdet')) with hL₁
  set L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * I.f * s.j))) :=
    (Bp.map Θ).toIntSubmodule with hL₂
  have hL₁' : L₁.toAddSubgroup = Op.map Θ := by
    rw [hL₁, ← map_integral_vectors_span R hRdet']
    rfl
  have hL₂' : L₂.toAddSubgroup = Bp.map Θ := AddSubgroup.toIntSubmodule_toAddSubgroup _
  have h12 : L₁ ≤ L₂ := by
    intro y hy
    have hy' : y ∈ L₁.toAddSubgroup := hy
    rw [hL₁'] at hy'
    show y ∈ L₂.toAddSubgroup
    rw [hL₂']
    exact AddSubgroup.map_mono hOB hy'
  have hrel2 : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = N := by
    rw [hL₁', hL₂', AddSubgroup.relIndex_map_map_of_injective Op Bp hΘinj, hrel]

  have hNR : ((N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hN0.ne')
  set β' := (blockBasis R hRdet').isUnitSMul (w := fun _ => ((N : ℝ))⁻¹) (fun _ => isUnit_iff_ne_zero.2 hNR)
    with hβ'
  have hsub : (L₂ : Set (EuclideanSpace ℝ (Fin (2 * I.f * s.j)))) ⊆ Submodule.span ℤ (Set.range β') := by
    intro w hw
    have hw' : w ∈ L₂.toAddSubgroup := hw
    rw [hL₂'] at hw'
    obtain ⟨a, ha, rfl⟩ := hw'
    have hNa : N • a ∈ Op := by
      rw [← hrel]
      exact AddSubgroup.nsmul_relIndex_mem Op ha
    have hNw : N • Θ a ∈ L₁ := by
      have : Θ (N • a) ∈ L₁.toAddSubgroup := by
        rw [hL₁']
        exact ⟨N • a, hNa, rfl⟩
      rwa [map_nsmul] at this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hNw
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, ?_⟩
    simp only [hβ', Basis.isUnitSMul_apply]
    have e : ∀ p, c p • ((N : ℝ)⁻¹ • blockBasis R hRdet' p) = (N : ℝ)⁻¹ • (c p • blockBasis R hRdet' p) :=
      fun p => smul_comm _ _ _
    simp only [e, ← Finset.smul_sum, hc]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN0.ne')]
  have : DiscreteTopology L₂ :=
    DiscreteTopology.of_subset (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range β'))) hsub
  have : IsZLattice ℝ L₂ := ⟨by
    rw [eq_top_iff, ← (blockBasis R hRdet').span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨p, rfl⟩
    exact h12 (Submodule.subset_span ⟨p, rfl⟩)⟩

  have hcov := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ h12
  rw [hrel2, covolume_blockBasis] at hcov
  have hht : ht I s = (∏ v, Complex.normSq (R v).det) / N := by
    rw [ht]
    simp only [hgram]
    rfl
  have hcov2 : ZLattice.covolume L₂ = t8K I s.j * ht I s := by
    have hpos := ZLattice.covolume_pos L₂ volume
    rw [hht]
    rw [div_eq_iff hpos.ne'] at hcov
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    field_simp
    linarith
  have hht0 : 0 ≤ ht I s := by
    rw [hht]
    exact div_nonneg (Finset.prod_nonneg fun v _ => Complex.normSq_nonneg _) (Nat.cast_nonneg _)

  obtain ⟨w, hw, hw0, hwb⟩ := hC L₂
  have hw' : w ∈ L₂.toAddSubgroup := hw
  rw [hL₂'] at hw'
  obtain ⟨a, ha, rfl⟩ := hw'
  refine ⟨lin a, ha, ?_, ?_⟩
  · intro h0
    apply hw0
    have : a = 0 := hlinj (by rw [h0, map_zero])
    rw [this, map_zero]
  · have hnorm : ‖Θ a‖ ^ 2 = ∑ v, ∑ i, ‖coordV I x v (lin a) i‖ ^ 2 := by
      rw [hΘ, blockTransform_norm_sq]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hlin, linearComb_apply, coord_linear_comb]
      exact (norm_sq_eq_of_gram_eq _ _ (hR v) _).symm
    rw [← hnorm]
    refine hwb.trans (le_of_eq ?_)
    rw [hcov2, Real.mul_rpow (integral_covolume_pos I s.j).le hht0, size, ← Real.rpow_mul_natCast hht0]
    have hf : (0 : ℝ) < I.f := by
      have : 0 < Fintype.card (InfinitePlace I.F) := Fintype.card_pos
      rw [card_infinite_places] at this
      exact_mod_cast this
    have hj : (0 : ℝ) < s.j := by exact_mod_cast s.j_pos
    have e : (1 : ℝ) / (2 * (I.f : ℝ) * (s.j : ℝ)) * ((2 : ℕ) : ℝ) = (2 : ℝ) / ((2 * I.f * s.j : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e]
    ring
end Formalism.L2.SG.Pf.Tau
