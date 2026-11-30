-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.degree_ratio_formula_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:07:47.075735+00:00
-- url     : https://prove2.me/submissions/92f408b8-fdb3-4afe-a39a-c7318bbb0274

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_0c.hex_83.Thm_Formalism_MainNotions_BridgeLemma_degree_ratio_product_formula
import Theorems.hex_5b.hex_58.Thm_Formalism_MainNotions_BridgeLemma_sza_spl_of_data
import Theorems.hex_ea.hex_e7.Thm_Formalism_MainNotions_BridgeLemma_sza_g_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C0 C' Cl Cg cb Cu cT CT : ℝ) :
    LocalBesselAndTopKernel.FamilyExpansionSecond D large₂ C0 C' Cl Cg cb Cu cT CT := by
  intro hM _ hR hH
  obtain ⟨hD, hH0, _⟩ := hH
  exact degree_ratio_product_formula D hM hR (sza_spl_of_data hD) (sza_g_ge hH0)
end Formalism.MainNotions.BridgeLemma
