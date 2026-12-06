-- Prove2me | solution 1 for GlobalTheory.IdeleArchBound.lintegral_stab_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:04.261961+00:00
-- url     : https://prove2.me/submissions/fd8493ea-fd49-4195-9bad-a1792ab2a9f0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_87.hex_2d.Thm_GlobalTheory_IdeleArchBound_lintegral_subgroup_lt_top
import Theorems.hex_1b.hex_0c.Thm_GlobalTheory_IdeleArchBound_sum_vec_mat
import Theorems.hex_02.hex_69.Thm_GlobalTheory_IdeleArchBound_mat_mul
import Theorems.hex_5f.hex_59.Thm_GlobalTheory_IdeleArchBound_mat_one
import Theorems.hex_e0.hex_a5.Thm_GlobalTheory_IdeleArchBound_vec_mul
import Theorems.hex_f5.hex_f1.Thm_GlobalTheory_IdeleArchBound_absInf_eq
import Theorems.hex_00.hex_15.Thm_GlobalTheory_IdeleArchBound_norm_vec_le
import Theorems.hex_5f.hex_09.Thm_GlobalTheory_IdeleArchBound_continuous_vec
import Theorems.hex_d5.hex_75.Thm_GlobalTheory_IdeleArchBound_exists_bilin
import Theorems.hex_40.hex_4e.Thm_GlobalTheory_IdeleArchBound_exists_mem_stab
import Theorems.hex_55.hex_92.Thm_GlobalTheory_IdeleArchBound_exists_compact
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_DefiniteQuotient_exists_compact
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_56.hex_33.Thm_GlobalTheory_IdeleTate_isOpen_stab
import Theorems.hex_df.hex_fa.Thm_GlobalTheory_Ker_CongTop_exists_compact
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_Mem_VolExists_isOpen_stab
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.IdeleArchBound
namespace GlobalTheory.IdeleArchBound
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s : ℕ), 1 ≤ s →
    ∃ N : ℕ, ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure →
      ∫⁻ l in (GlobalTheory.IdeleTate.stab F E : Set (AE F E)ˣ),
        ENNReal.ofReal (((1 + GlobalTheory.IdeleDecay.size F E l.1) ^ N)⁻¹ * (GlobalTheory.IdeleTate.absInf F E l : ℝ) ^ s) ∂μ < ⊤ := by
  intro F E _ _ _ _ _ s hs
  classical
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  refine ⟨Module.finrank ℝ (Fin (Module.finrank F E) → mixedEmbedding.mixedSpace F) * (k + 1) + 1, fun μ hμ => ?_⟩
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (AE F E) := GlobalTheory.Doubling.isTopologicalRing_tens
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
  haveI : LocallyCompactSpace (AE F E) := e.isClosedEmbedding.locallyCompactSpace
  haveI : SecondCountableTopology (AE F E) := e.secondCountableTopology
  haveI : T2Space (AE F E) := e.isEmbedding.t2Space
  haveI : SecondCountableTopology (AE F E)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  haveI : LocallyCompactSpace (AE F E)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  haveI : LocallyCompactSpace (AE F E)ˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  haveI : SecondCountableTopology (AE F E)ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  haveI : SigmaCompactSpace (AE F E)ˣ := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SFinite μ :=
    @instSFiniteOfSigmaFinite _ _ _ (MeasureTheory.SigmaFinite.of_isFiniteMeasureOnCompacts μ)
  haveI : BorelSpace (AE F E)ˣ := ⟨rfl⟩
  letI : MeasurableSpace (Fin (Module.finrank F E) → mixedEmbedding.mixedSpace F) := borel _
  haveI : BorelSpace (Fin (Module.finrank F E) → mixedEmbedding.mixedSpace F) := ⟨rfl⟩
  obtain ⟨L, hL, hdet⟩ := exists_bilin F E
  have hL' : ∀ x w, L (vec F E x) w = mat F E x *ᵥ w := fun x w => by rw [hL, sum_vec_mat]
  have key := lintegral_subgroup_lt_top μ (GlobalTheory.IdeleTate.stab F E) (GlobalTheory.IdeleTate.isOpen_stab F E).measurableSet L
    (fun l => vec F E l.1) (continuous_vec.comp Units.continuous_val).measurable
    (ContinuousLinearMap.ext fun w => by
      rw [hL', Units.val_one, mat_one, Matrix.one_mulVec, ContinuousLinearMap.id_apply])
    (fun g h => ContinuousLinearMap.ext fun w => by
      rw [ContinuousLinearMap.comp_apply, hL', hL', hL', Units.val_mul, mat_mul, Matrix.mulVec_mulVec])
    (fun g h => by rw [hL', Units.val_mul, vec_mul])
    (fun x hx => exists_mem_stab x (by rwa [hdet] at hx))
    (fun R => by
      obtain ⟨K, hK, hK'⟩ := exists_compact F E R
      have hc := Units.isClosedEmbedding_embedProduct.isCompact_preimage
        (hK.prod (hK.image MulOpposite.continuous_op))
      refine lt_of_le_of_lt (measure_mono fun g hg => ?_) hc.measure_lt_top
      exact ⟨hK' g hg.1 hg.2.1, _, hK' g⁻¹ (inv_mem hg.1) hg.2.2, rfl⟩) k
  refine lt_of_le_of_lt (lintegral_mono fun l => ENNReal.ofReal_le_ofReal ?_) key
  rw [hdet, sum_vec_mat, ← absInf_eq]
  gcongr
  exact norm_vec_le _
end GlobalTheory.IdeleArchBound
