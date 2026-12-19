-- Prove2me | solution 1 for GlobalTheory.ThK.GlobLocal.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:45:11.338022+00:00
-- url     : https://prove2.me/submissions/efc0e21a-d514-47d2-9698-4325a8fc141b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_c6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsInvariantSubspace
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwinersStatement
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_21.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplitStatement
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHypPlaneSplitStatement
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedOrbitalIntegralAsymptoticBound
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_78.hex_f7.Thm_GlobalTheory_DoublingEv_IsTame_mapsTo
import Theorems.hex_97.hex_82.Thm_GlobalTheory_FinFactor_Loc_symm
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GlobLocal
variable {M A S Y : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup A] [Module ℂ A] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.ThK.GlobLocal
theorem _root_.solution (N : Submodule ℂ M) (sch : Submodule ℂ A) (s : Submodule ℂ S) (t : Submodule ℂ Y) (L : M → A → ℂ)
    (add₁ : ∀ x ∈ N, ∀ y ∈ N, ∀ a ∈ sch, L (x + y) a = L x a + L y a)
    (smul₁ : ∀ (c : ℂ) x a, L (c • x) a = c * L x a)
    (add₂ : ∀ x ∈ N, ∀ a ∈ sch, ∀ b ∈ sch, L x (a + b) = L x a + L x b)
    (smul₂ : ∀ (c : ℂ) x a, L x (c • a) = starRingEnd ℂ c * L x a)
    (ι : S →ₗ[ℂ] Y) (hι : Set.BijOn ι (s : Set S) (t : Set Y)) (T : S →ₗ[ℂ] M) (hT : ∀ φ ∈ s, T φ ∈ N)
    (U : S →ₗ[ℂ] A) (hU : ∀ φ ∈ s, U φ ∈ sch) :
    ∃ Bf : t →ₗ[ℂ] t →ₗ⋆[ℂ] ℂ, ∀ φ ∈ s, ∀ φ' ∈ s, ∀ Ψ Ψ' : t, Ψ.1 = ι φ → Ψ'.1 = ι φ' → Bf Ψ Ψ' = L (T φ) (U φ') := by
  let ι₀ : s →ₗ[ℂ] t := ι.restrict fun x hx => hι.mapsTo hx
  have hb : Function.Bijective ι₀ := by
    refine ⟨fun x y h => Subtype.ext (hι.injOn x.2 y.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := hι.surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let j : t ≃ₗ[ℂ] s := (LinearEquiv.ofBijective ι₀ hb).symm
  have hj : ∀ φ ∈ s, ∀ Ψ : t, Ψ.1 = ι φ → (j Ψ).1 = φ := fun φ hφ Ψ h => by
    have : j Ψ = ⟨φ, hφ⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext h
    rw [this]
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun Ψ Ψ' => L (T (j Ψ).1) (U (j Ψ').1)) ?_ ?_ ?_ ?_, ?_⟩
  · intro x y z
    rw [map_add, Submodule.coe_add, map_add, add₁ _ (hT _ (j x).2) _ (hT _ (j y).2) _ (hU _ (j z).2)]
  · intro c x z
    rw [map_smul, Submodule.coe_smul, map_smul, smul₁]
    rfl
  · intro x y z
    rw [map_add, Submodule.coe_add, map_add, add₂ _ (hT _ (j x).2) _ (hU _ (j y).2) _ (hU _ (j z).2)]
  · intro c x z
    rw [map_smul, Submodule.coe_smul, map_smul, smul₂]
    rfl
  · intro φ hφ φ' hφ' Ψ Ψ' h h'
    rw [LinearMap.mk₂'ₛₗ_apply, hj φ hφ Ψ h, hj φ' hφ' Ψ' h']
end GlobalTheory.ThK.GlobLocal
