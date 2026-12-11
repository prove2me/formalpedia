-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinitePart.eq_zero_of_mem_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:41.771962+00:00
-- url     : https://prove2.me/submissions/7305f1d1-ff73-42b6-ab8b-325968c31607

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
import Definitions.hex_8c.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFiniteVectorsHoldsStatement
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_19.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfToL2MemIrreducible
import Theorems.hex_95.hex_73.Thm_GlobalTheory_CompanionTheory_FinitePart_lie_mem
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_77.hex_33.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_orthogonal
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_orthogonal
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_R
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_LatVecPair_classes
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_73.hex_05.Thm_GlobalTheory_UnitaryHighestWeight_stable
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0b.hex_bb.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_orthogonal
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_ea.hex_48.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5
import Theorems.hex_63.hex_8c.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_range_toL2__8698e115387a
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.IrredMod
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinitePart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CompanionTheory.FinitePart
theorem _root_.solution {π : CuspSub E a} (hm : ∀ φ ∈ π.V, MemL2Quotient (latticeGL E a) μ φ.1)
    {H : Submodule ℂ (L2 (latticeGL E a) μ)} (hH : IsSubrep (R (latticeGL E a) μ) H) (h0 : H ≠ ⊥)
    (hle : H ≤ (classes π.V μ).topologicalClosure) (ψ : π.V) (hψ : toL2ₗ μ π.V hm ψ ∈ Hᗮ) : ψ = 0 := by
  have hZ : IsSubrep (R (latticeGL E a) μ) Hᗮ := hH.orthogonal (isUnitaryRep_R (latticeGL E a) μ)
  let N : Submodule ℂ (Sm E a) := (Hᗮ.comap (toL2ₗ μ π.V hm)).map π.V.subtype
  have hNs : IsStable N := by
    rintro o _ ⟨θ, hθ, rfl⟩
    cases o with
    | fin k =>
      have h2 := hZ.2 (finGL E a k) _ (show toL2ₗ μ π.V hm θ ∈ Hᗮ from hθ)
      rw [R_toL2ₗ hm θ (π.stable (.fin k) _ θ.2)] at h2
      exact ⟨⟨_, π.stable (.fin k) _ θ.2⟩, h2, rfl⟩
    | cpt k =>
      have h2 := hZ.2 (((infGL E a).comp Unitary.toUnits) k) _ (show toL2ₗ μ π.V hm θ ∈ Hᗮ from hθ)
      rw [R_toL2ₗ hm θ (π.stable (.cpt k) _ θ.2)] at h2
      exact ⟨⟨_, π.stable (.cpt k) _ θ.2⟩, h2, rfl⟩
    | lie X => exact ⟨⟨_, π.stable (.lie X) _ θ.2⟩,
        lie_mem hZ hm π.stable (fun φ hφ => (π.cusp φ hφ).1) X θ hθ, rfl⟩
  rcases π.irred N (Submodule.map_subtype_le _ _) hNs with hb | ht
  · have : ψ.1 ∈ N := ⟨ψ, hψ, rfl⟩
    rw [hb] at this
    exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
  · exfalso
    have hcl : classes π.V μ ≤ Hᗮ := by
      intro F hF
      obtain ⟨θ, rfl⟩ := (range_toL2ₗ hm).ge hF
      obtain ⟨θ', hθ', e⟩ := ht.ge θ.2
      rwa [show θ = θ' from Subtype.ext e.symm]
    have hcl' : (classes π.V μ).topologicalClosure ≤ Hᗮ :=
      Submodule.topologicalClosure_minimal _ hcl hZ.1
    exact h0 (eq_bot_iff.2 fun x hx => by
      have := (Submodule.mem_orthogonal' _ _).1 (hcl' (hle hx)) x hx
      exact (Submodule.mem_bot ℂ).2 (inner_self_eq_zero.1 this))
end GlobalTheory.CompanionTheory.FinitePart
