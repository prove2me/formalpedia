-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinitePart.exists_irred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:26:27.77037+00:00
-- url     : https://prove2.me/submissions/6af58fce-297f-4321-af61-1bc05dd91cd2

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
import Theorems.hex_88.hex_bc.Thm_GlobalTheory_CompanionTheory_FinitePart_enoughCompact_Rcusp
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_isSubrep_rep_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e6.hex_c0.Thm_GlobalTheory_CuspRep_CuspidalL2GL_isIrredSubrep_map
import Theorems.hex_cb.hex_fa.Thm_GlobalTheory_CuspRep_CuspidalL2GL_isUnitaryRep_Rcusp
import Theorems.hex_f0.hex_bb.Thm_GlobalTheory_Cusp_isUnitaryRep_Rcusp
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {C : Submodule ℂ (L2 (latticeGL E a) μ)} (hC : IsSubrep (R (latticeGL E a) μ) C)
    (hCc : C ≤ L2cusp μ) (h0 : C ≠ ⊥) : ∃ H ≤ C, IsIrredSubrep (R (latticeGL E a) μ) H := by
  have e : (C.comap (L2cusp μ).subtype).map (L2cusp μ).subtype = C := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hCc]
  have hW : IsSubrep (Rcusp μ) (C.comap (L2cusp μ).subtype) :=
    (isSubrep_L2cusp μ).isSubrep_rep_iff.2 (e.symm ▸ hC)
  have hW0 : C.comap (L2cusp μ).subtype ≠ ⊥ := fun hb => h0 (by rw [← e, hb, Submodule.map_bot])
  obtain ⟨X, hX, hi⟩ := enoughCompact_Rcusp.exists_irred_le (isUnitaryRep_Rcusp μ) hW hW0
  exact ⟨X.map (L2cusp μ).subtype, e ▸ Submodule.map_mono hX, isIrredSubrep_map hi⟩
end GlobalTheory.CompanionTheory.FinitePart
