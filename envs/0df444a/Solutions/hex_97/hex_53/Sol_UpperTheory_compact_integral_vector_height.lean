-- Prove2me | solution 1 for UpperTheory.compact_integral_vector_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:57.403835+00:00
-- url     : https://prove2.me/submissions/aa5ad38d-d922-46f9-94ff-25ff459409e6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_30.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactIntegralVectorHeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_84.hex_c9.Thm_GlobalTheory_TateConv_absE_eq
import Theorems.hex_63.hex_65.Thm_GlobalTheory_TateConv_idl_val
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_70.hex_5a.Thm_GroundTheory_Automorphic_Reduction_exists_isCompact_mul_mem_of_ideleModule_mem_Icc
import Theorems.hex_9b.hex_81.Thm_GroundTheory_Automorphic_Reduction_ideleModule_posIdele
import Theorems.hex_fa.hex_9a.Thm_GroundTheory_Automorphic_Reduction_norm_posIdele_infinite
import Theorems.hex_ee.hex_2b.Thm_GroundTheory_Automorphic_Reduction_posIdele_finite
import Theorems.hex_7e.hex_fe.Thm_GroundTheory_Global_algebraMap_mem_idealFiniteAdeles_iff
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul


section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped nonZeroDivisors in
private theorem nat_den (K : Type) [Field K] [NumberField K] (L : FractionalIdeal (𝓞 K)⁰ K) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ L, IsIntegral ℤ ((m : K) * x) := by
  obtain ⟨a, ha, hL⟩ := L.isFractional
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  refine ⟨Ideal.absNorm (Ideal.span {a}), Nat.pos_of_ne_zero ?_, fun x hx => ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ha0
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
    obtain ⟨y, hy⟩ := hL x hx
    have h1 : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : K) * x = algebraMap (𝓞 K) K (b * y) := by
      rw [map_mul, hy, Algebra.smul_def, ← mul_assoc, ← map_mul, hb, map_natCast]
    rw [h1]
    exact RingOfIntegers.isIntegral_coe _
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic.Reduction in
private theorem adelic (K : Type) [Field K] [NumberField K] (D : Set (AdeleRing (𝓞 K) K)) (hD : IsCompact D) :
    ∃ (m : ℕ) (B : ℝ), 0 < m ∧ ∀ t : IdeleGroup K, ∃ (ξ : Kˣ) (ρ : ℝ), 0 < ρ ∧
      (ideleModule K t : ℝ) = ρ ^ Module.finrank ℚ K ∧
      ∀ x : K, (t : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) x ∈ D →
        IsIntegral ℤ ((m : K) * ((ξ : K) * x)) ∧ ∀ φ : K →+* ℂ, ρ * ‖φ ((ξ : K) * x)‖ ≤ B := by
  obtain ⟨S, hS, hSm⟩ := exists_isCompact_mul_mem_of_ideleModule_mem_Icc (K := K) one_pos 1
  set D' := (fun p : IdeleGroup K × AdeleRing (𝓞 K) K =>
    ((p.1⁻¹ : IdeleGroup K) : AdeleRing (𝓞 K) K) * p.2) '' (S ×ˢ D) with hD'def
  have hD' : IsCompact D' := (hS.prod hD).image
    ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).mul continuous_snd)
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles (hD'.image continuous_snd)
  obtain ⟨m, hm, hmL⟩ := nat_den K L.1
  have hc : Continuous fun y : AdeleRing (𝓞 K) K => ∑ w : InfinitePlace K, ‖y.1 w‖ :=
    continuous_finsetSum _ fun w _ => continuous_norm.comp ((continuous_apply w).comp continuous_fst)
  obtain ⟨B, hB⟩ := hD'.bddAbove_image hc.continuousOn
  refine ⟨m, B, hm, fun t => ?_⟩
  have hn : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have ht : 0 < (ideleModule K t : ℝ) := (ideleModule K t).2
  set ρ : ℝ := (ideleModule K t : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ht _
  have hρn : ρ ^ Module.finrank ℚ K = (ideleModule K t : ℝ) := Real.rpow_inv_natCast_pow ht.le hn
  set z : IdeleGroup K := posIdele ρ hρ with hz
  have hzt : ideleModule K z = ideleModule K t := Subtype.ext ((ideleModule_posIdele ρ hρ).trans hρn)
  have h1 : (ideleModule K (t * z⁻¹) : ℝ) = 1 := by
    rw [map_mul, map_inv, hzt, mul_inv_cancel]; rfl
  obtain ⟨c, hcS⟩ := hSm (t * z⁻¹) h1.ge h1.le
  refine ⟨c⁻¹, ρ, hρ, hρn.symm, fun x hx => ?_⟩
  have hmem : (z : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (((c⁻¹ : Kˣ) : K) * x) ∈ D' := by
    refine ⟨(_, _), ⟨hcS, hx⟩, ?_⟩
    have e : (diagonal K c * (t * z⁻¹))⁻¹ * t = z * diagonal K c⁻¹ := by
      rw [map_inv, mul_inv, mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel, one_mul, mul_comm]
    show (((diagonal K c * (t * z⁻¹))⁻¹ : IdeleGroup K) : AdeleRing (𝓞 K) K) * (_ * _) = _
    rw [← mul_assoc, ← Units.val_mul, e, Units.val_mul, coe_diagonal, map_mul, mul_assoc]
  generalize ((c⁻¹ : Kˣ) : K) * x = y at hmem
  constructor
  · apply hmL
    rw [← algebraMap_mem_idealFiniteAdeles_iff]
    have h2 := hL ⟨_, hmem, rfl⟩
    have h3 : ((z : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) y).2 =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) y := by
      ext v
      rw [adele_snd_mul_apply, hz, posIdele_finite, one_mul]
      rfl
    rw [← h3]
    exact h2
  · intro φ
    have h2 := hB ⟨_, hmem, rfl⟩
    refine le_trans ?_ ((Finset.single_le_sum (f := fun w : InfinitePlace K =>
      ‖((z : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) y).1 w‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (InfinitePlace.mk φ))).trans h2)
    rw [adele_fst_mul_apply, norm_mul, hz, norm_posIdele_infinite]
    refine le_of_eq (congrArg _ ?_)
    rw [← InfinitePlace.apply]
    exact (NumberField.InfinitePlace.Completion.norm_coe (InfinitePlace.mk φ) (WithAbs.toAbs _ y)).symm
end

set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
namespace UpperTheory
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (C : Set (Fin d → AE F E)), IsCompact C → ∃ (m : ℕ) (c : ℝ), 0 < m ∧
        ∀ (w : Fin d → E) (t : (AE F E)ˣ), t.1 • incV F w ∈ C → ∃ ξ : Eˣ, (∀ i, IsIntegral ℤ ((m : E) * ((ξ : E) * w i))) ∧
          (absE F E t : ℝ) * (∑ i, ∑ φ : E →+* ℂ, ‖φ ((ξ : E) * w i)‖) ^ Module.finrank ℚ E ≤ c := by
  intro F E _ _ _ _ _ d C hC
  have hD : IsCompact (⋃ i : Fin d, (fun y : Fin d → AE F E => GlobalTheory.TateConv.tens F E (y i)) '' C) :=
    isCompact_iUnion fun i => hC.image ((GlobalTheory.TateConv.continuous_tens F E).comp (continuous_apply i))
  obtain ⟨m, B, hm, h⟩ := adelic E _ hD
  refine ⟨m, (∑ _i : Fin d, ∑ _φ : E →+* ℂ, B) ^ Module.finrank ℚ E, hm, fun w t ht => ?_⟩
  obtain ⟨ξ, ρ, hρ, hmod, hx⟩ := h (GlobalTheory.TateConv.idl F E t)
  have hw := fun i => hx (w i) (Set.mem_iUnion.2 ⟨i, _, ht, by
    have e : GlobalTheory.TateConv.tens F E (incV F w i) = algebraMap E (AdeleRing (𝓞 E) E) (w i) := by
      refine (GroundTheory.Global.AdeleBaseChange.adeleTensorAlgEquivLeft_tmul (K := F) 1 (w i)).trans ?_
      rw [map_one, mul_one]
    show GlobalTheory.TateConv.tens F E (t.1 * incV F w i) = _
    rw [map_mul, e, GlobalTheory.TateConv.idl_val]⟩)
  refine ⟨ξ, fun i => (hw i).1, ?_⟩
  rw [GlobalTheory.TateConv.absE_eq, hmod, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun φ _ => (hw i).2 φ
end UpperTheory
