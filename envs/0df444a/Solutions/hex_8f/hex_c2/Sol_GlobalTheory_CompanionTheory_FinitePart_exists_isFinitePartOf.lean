-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinitePart.exists_isFinitePartOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:33:11.113473+00:00
-- url     : https://prove2.me/submissions/d9c18abb-3475-460f-a734-7e8d24edc200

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
import Theorems.hex_72.hex_55.Thm_GlobalTheory_CompanionTheory_FinitePart_exists_irred_le
import Theorems.hex_5c.hex_1e.Thm_GlobalTheory_CompanionTheory_FinitePart_eq_zero_of_mem_orthogonal
import Theorems.hex_f2.hex_85.Thm_GlobalTheory_CompanionTheory_FinitePart_mem_of_toL2_mem_irreducible
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_19.hex_13.Thm_GlobalTheory_CompanionTheory_ConstTerm_continuous_of_isOpen_stab
import Theorems.hex_eb.hex_16.Thm_GlobalTheory_CompanionTheory_CuspFinGL_Split_cuspFormsBoundedGL
import Theorems.hex_cf.hex_77.Thm_GlobalTheory_CompanionTheory_CuspForms_memL2_and_bounded_of_normalised
import Theorems.hex_c6.hex_f3.Thm_GlobalTheory_CompanionTheory_CuspIrred_isSubrep_closure
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_classes_le
import Theorems.hex_81.hex_9d.Thm_GlobalTheory_CuspRep_CuspidalL2GL_toL2_mem_classes
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_LatVecPair_classes
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e4.hex_c6.Thm_GlobalTheory_T_cusp_finite_vectors_holds
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_73.hex_05.Thm_GlobalTheory_UnitaryHighestWeight_stable
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
variable (μ)
namespace GlobalTheory.CompanionTheory.FinitePart
theorem _root_.solution (π : CuspSub E a) (hπ : IsNormalised π) :
    ∃ H, IsIrredSubrep (R (latticeGL E a) μ) H ∧ IsFinitePartOf μ π H := by
  have hm : ∀ φ ∈ π.V, MemL2Quotient (latticeGL E a) μ φ.1 := fun φ hφ =>
    (GlobalTheory.CompanionTheory.CuspForms.memL2_and_bounded_of_normalised GlobalTheory.CompanionTheory.CuspFinGL.Split.cuspFormsBoundedGL E a μ π hπ φ hφ).1
  have hWa : ∀ ψ ∈ π.V, IsAutForm ψ := fun ψ h => (π.cusp ψ h).1
  have hC : IsSubrep (R (latticeGL E a) μ) (classes π.V μ).topologicalClosure :=
    GlobalTheory.CompanionTheory.CuspIrred.isSubrep_closure π.stable fun φ h => ⟨hWa φ h, hm φ h⟩
  have hCc : (classes π.V μ).topologicalClosure ≤ L2cusp μ := closure_classes_le_L2cusp π.cusp hπ
  have hC0 : (classes π.V μ).topologicalClosure ≠ ⊥ := by
    obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
    refine (Submodule.ne_bot_iff _).2 ⟨_, Submodule.le_topologicalClosure _ (toL2_mem_classes hφ (hm φ hφ)),
      toL2_ne_zero (hm φ hφ) (ContAut.continuous_of_isOpen_stab E a φ (hWa φ hφ).level) fun e => h0 (Subtype.ext e)⟩
  obtain ⟨H, hHC, hi⟩ := exists_irred_le hC hCc hC0
  have hcusp : H ≤ L2cusp μ := hHC.trans hCc
  obtain ⟨π₀, hf⟩ := GlobalTheory.T.cusp_finite_vectors_holds E a μ H hcusp hi
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π₀.ne_bot
  have hφπ : φ ∈ π.V := mem_of_toL2_mem_irreducible π.stable hWa hm hC rfl hcusp hi hHC
    (fun ψ hψ => eq_zero_of_mem_orthogonal hm hi.1 hi.2.1 hHC ψ hψ) φ (π₀.cusp φ hφ).1 (hf.finitePartMemL2 φ hφ)
    (hf.classes_le (toL2_mem_classes hφ (hf.finitePartMemL2 φ hφ)))
  have hs : IsStable (π₀.V ⊓ π.V) := fun o ψ h => ⟨π₀.stable o ψ h.1, π.stable o ψ h.2⟩
  have hne : π₀.V ⊓ π.V ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨φ, ⟨hφ, hφπ⟩, h0⟩
  have e0 := (π₀.irred _ inf_le_left hs).resolve_left hne
  have e1 := (π.irred _ inf_le_right hs).resolve_left hne
  have e : π₀ = π := CuspSub.ext (e0.symm.trans e1)
  exact ⟨H, hi, e ▸ hf⟩
end GlobalTheory.CompanionTheory.FinitePart
