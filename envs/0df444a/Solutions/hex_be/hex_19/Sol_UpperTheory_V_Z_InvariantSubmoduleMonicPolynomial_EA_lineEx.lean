-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA.lineEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:06:42.042622+00:00
-- url     : https://prove2.me/submissions/adc6f8eb-0ad8-4f1d-8b60-9d05b9d11ce2

import Definitions.hex_62.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_LAbove
import Definitions.hex_64.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_IntegralMemFd
import Definitions.hex_71.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_PiLaws
import Definitions.hex_5d.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_LineVal
import Definitions.hex_39.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SecCrit
import Definitions.hex_07.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_IdempotentTraces_TypeOf
import Definitions.hex_b3.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_LevLaws
import Definitions.hex_8b.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MaximalCompactUniqueArchFiniteDecomposition
import Definitions.hex_71.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanMaximalCompactTranslatesOfF
import Definitions.hex_6f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCuspidalSectionFromLeviAverage
import Definitions.hex_b0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LeviInducedSectionFixedByArchIdempotentAndLevel
import Definitions.hex_36.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLevelAndKTypeVectorForLeviInduction
import Definitions.hex_99.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IntegralCompression_ContinuousEntryCharacters_LineEx
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LevelActionLaws_levLaws
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_21.hex_18.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_EA_lineVal
import Theorems.hex_16.hex_07.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_EA_piLaws
import Theorems.hex_b8.hex_0d.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_EA_vecEx
import Theorems.hex_64.hex_7b.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_typeOf
import Theorems.hex_a2.hex_74.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_IwahoriBlocks_levLaws
import Theorems.hex_d5.hex_34.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_secCrit
import Theorems.hex_e2.hex_4d.Thm_UpperTheory_exists_cuspidal_section_from_levi_average
import Theorems.hex_5c.hex_93.Thm_UpperTheory_exists_level_and_KTypeVector_for_leviInduction
import Theorems.hex_37.hex_ae.Thm_UpperTheory_finiteDimensional_span_maximalCompact_translates_of_fix
import Theorems.hex_a6.hex_0a.Thm_UpperTheory_leviInducedSection_fixed_by_archIdempotent_and_level
import Theorems.hex_b5.hex_4b.Thm_UpperTheory_maximalCompact_unique_arch_finite_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Filter Topology Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.ArchWhittakerC UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
open scoped ComplexConjugate Classical InnerProductSpace
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (ι : Type) [Fintype ι] (C : Co K ι) (μ₂ : Measure (G1 K 2)) [μ₂.IsHaarMeasure] (τ₁ τ₂ : Submodule ℂ (L2 μ₂)), Pair μ₂ τ₁ τ₂ →
      ∀ (μ : Measure U4) (e : ι → U4 → ℂ) n q n' q' (x : ι → U4), Haar4 μ → ExtP μ e n q n' q' x →
      (∀ i, ∃ v ∈ τ₁, C.Pi μ₂ i (n i) (q i) v ≠ 0) → (∀ i, ∃ v ∈ τ₂, C.Pi μ₂ i (n' i) (q' i) v ≠ 0) →
      ∀ S : Finset (Pl K), SphOff μ₂ τ₁ S → SphOff μ₂ τ₂ S →
        ∃ (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)) (f : G1 K (2 + 2) → ℂ), Lev U ∧ f ≠ 0 ∧ IsSec τ₁ τ₂ f ∧ FixA (C.κ₄ μ) (C.e e) f ∧ FixF (levOn S U) f := by
  intro K _ _ _ ι _ C μ₂ _ τ₁ τ₂ hP μ e n q n' q' x hμ hE h₁ h₂ S hS₁ hS₂
  obtain ⟨U₁, φ₁, hU₁, hφ₁, hR₁, hB₁, hA₁, hF₁⟩ := vecEx K ι C μ₂ τ₁ hP.irr₁ n q h₁ S hS₁
  obtain ⟨U₂, φ₂, hU₂, hφ₂, hR₂, hB₂, hA₂, hF₂⟩ := vecEx K ι C μ₂ τ₂ hP.irr₂ n' q' h₂ S hS₂
  obtain ⟨-, -, hId, -⟩ := piLaws K ι C μ₂
  have hfd : ∀ (p : archCompact K 2 → ℂ) (V : ∀ w : Pl K, Subgroup (Gw 2 w)) (φ : G1 K 2 → ℂ), IdemA C.κ₂ p → Lev V → Continuous φ → FixA C.κ₂ p φ →
      FixF (levOn S V) φ → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : KG K 2 => fun m => φ (m * k))) := by
    intro p V φ hp hV hc ha hf
    obtain ⟨hco, hle⟩ := (IwahoriBlocks.levLaws (K := K) 2 S).1 V hV
    obtain ⟨D, hD, -⟩ := typeOf K 2 C.κ₂ p hp (levOn S V) hle hco.2
    exact UpperTheory.finiteDimensional_span_maximalCompact_translates_of_fix D φ hc ((hD.fix φ hc).2 ⟨ha, hf⟩)
  obtain ⟨U, ρ, Ψ, c, hU, hρ, hρi, hΨ, hN, hΨA, hΨF, hc, hval⟩ := UpperTheory.exists_level_and_KTypeVector_for_leviInduction K ι C μ e n q n' q' x hμ hE S U₁ U₂ hU₁ hU₂
  obtain ⟨f, hfc, hfb, hfu, hfr, hfs, hform⟩ := UpperTheory.exists_cuspidal_section_from_levi_average μ₂ τ₁ τ₂ hP.irr₁ hP.irr₂ ρ hρ hρi Ψ hΨ hN φ₁ φ₂ hR₁.cont hR₂.cont hB₁ hB₂ hR₁.rep hR₂.rep
    (hfd _ U₁ φ₁ (hId n q) hU₁ hR₁.cont hA₁ hF₁) (hfd _ U₂ φ₂ (hId n' q') hU₂ hR₂.cont hA₂ hF₂)
  obtain ⟨hfixA, hfixF⟩ := UpperTheory.leviInducedSection_fixed_by_archIdempotent_and_level ρ hρ Ψ hΨ φ₁ φ₂ hR₁.cont hR₂.cont hB₁ hB₂ f hform
  obtain ⟨hIdem, -⟩ := lineVal K ι C μ₂ τ₁ τ₂ hP μ e n q n' q' x hμ hE
  obtain ⟨hco, hle⟩ := (IwahoriBlocks.levLaws (K := K) (2 + 2) S).1 U hU
  have fA := hfixA _ _ hIdem hΨA
  have fF := hfixF _ hle hΨF
  obtain ⟨D, hD, -⟩ := typeOf K (2 + 2) (C.κ₄ μ) (C.e e) hIdem (levOn S U) hle hco.2
  have hDf : D.Fix f := (hD.fix f hfc).2 ⟨fA, fF⟩
  refine ⟨U, f, hU, ?_, (secCrit μ₂ τ₁ τ₂ D hP.irr₁ hP.irr₂ f hDf).2 ⟨hfc, hfb, hfu, hfr, hfs⟩, fA, fF⟩
  intro h0
  obtain ⟨m₁, hm₁⟩ := Function.ne_iff.1 hφ₁
  obtain ⟨m₂, hm₂⟩ := Function.ne_iff.1 hφ₂
  obtain ⟨-, -, -, -, -, -, hkA, -⟩ := UpperTheory.maximalCompact_unique_arch_finite_decomposition (K := K) (2 + 2)
  have hv := hform 0 m₁ m₂ 0 _ (hkA ((C.Φ (2 + 2)).symm x))
  rw [hval φ₁ φ₂ hR₁.cont hR₂.cont hA₁ hA₂ hF₁ hF₂ m₁ m₂, h0] at hv
  have : (c : ℂ) * φ₁ m₁ * φ₂ m₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast hc.ne') hm₁) hm₂
  exact this hv.symm
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.EA
