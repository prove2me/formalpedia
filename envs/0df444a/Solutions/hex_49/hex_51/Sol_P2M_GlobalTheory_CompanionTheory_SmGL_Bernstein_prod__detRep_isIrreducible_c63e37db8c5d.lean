-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SmGL_Bernstein_prod__detRep_isIrreducible_c63e37db8c5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:06.920431+00:00
-- url     : https://prove2.me/submissions/3a4bc869-4d9b-4d54-9b4f-4bebe699ff5c

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_58.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdmissibleDegenerate
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_43.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitarisableDegenerateSeries
import Definitions.hex_87.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialSubrepresentation
import Definitions.hex_19.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitarySemisimpleStatement
import Definitions.hex_2c.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharactersStatement
import Definitions.hex_bb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedTwoCharactersNotScalarStatement
import Definitions.hex_39.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Imports
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_19.hex_14.Thm_GlobalTheory_CompanionTheory_DegPrinSeries_nontrivial_subrepresentation
import Theorems.hex_04.hex_32.Thm_GlobalTheory_CompanionTheory_DegenSeries_isAdmissible_degenerate
import Theorems.hex_dc.hex_b9.Thm_GlobalTheory_CompanionTheory_DegenerateSeries_isUnitarisable_degenerateSeries
import Theorems.hex_00.hex_02.Thm_GlobalTheory_CompanionTheory_SmGL_exists_compact_open_subgroup_subset
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5d.hex_ea.Thm_GlobalTheory_T_admissible_unitary_semisimple
import Theorems.hex_30.hex_d9.Thm_GlobalTheory_T_induced_two_characters_not_scalar
import Theorems.hex_46.hex_77.Thm_GlobalTheory_T_jacquet_induced_two_characters
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmGL GlobalTheory.CompanionTheory.SmGL.Bernstein
namespace GlobalTheory.CompanionTheory.SmGL.Bernstein
theorem _root_.solution :
    (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      JacquetOfInducedFiltration k) →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (a b : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ →
      IsUnitaryChar χ₂ → (a ≠ b ∨ χ₁ ≠ χ₂) →
      (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible := by
  intro hJ k _ _ _ _ a b χ₁ χ₂ s₁ s₂ u₁ u₂ hne
  haveI := GlobalTheory.CompanionTheory.DegPrinSeries.nontrivial_subrepresentation k a b χ₁ χ₂ s₁ s₂
  show IsSimpleOrder (Subrepresentation (parInd (two (stdSum (rfl : a + b = a + b)))
    ((extTensor (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).comp (leviTwo k (Fin a) (Fin b)).symm.toMonoidHom)))
  refine ⟨fun W => ?_⟩
  obtain ⟨W', hc⟩ := GlobalTheory.T.admissible_unitary_semisimple _ (GlobalTheory.CompanionTheory.SmGL.exists_compact_open_subgroup_subset k (a + b))
    (GlobalTheory.CompanionTheory.DegenSeries.isAdmissible_degenerate k a b χ₁ χ₂ s₁ s₂)
    (GlobalTheory.CompanionTheory.DegenerateSeries.isUnitarisable_degenerateSeries k a b χ₁ χ₂ s₁ s₂ u₁ u₂) W
  by_contra h
  push_neg at h
  have hW' : W' ≠ ⊥ := by
    rintro rfl
    exact h.2 (eq_top_of_isCompl_bot hc)
  exact GlobalTheory.T.induced_two_characters_not_scalar k a b χ₁ χ₂ W W' hc h.1 hW'
    (GlobalTheory.T.jacquet_induced_two_characters k a b χ₁ χ₂ (hJ k) s₁ s₂ u₁ u₂ hne)
end GlobalTheory.CompanionTheory.SmGL.Bernstein
