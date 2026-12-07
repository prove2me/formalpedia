-- Prove2me | solution 2 for PositivityTheory.RgDs.kTypesAbove_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:06:18.705984+00:00
-- url     : https://prove2.me/submissions/5a0d6ff6-9a1e-4d75-b936-f0894bac27a0

import Definitions.hex_78.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_InConeRefl
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_06.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_Development
import Theorems.hex_68.hex_9d.Thm_CompanionTheory_RgDs_kTypesAbove_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.RgDs
open ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hL : ExplicitFunctionSquareIntegrable) (hK : Key) (hH : Hilb) : GlobalTheory.Dec.KTypesAbove := by
  first
  | exact (CompanionTheory.RgDs.kTypesAbove_of hL hK hH)
  | (intros; exact (CompanionTheory.RgDs.kTypesAbove_of hL hK hH))
  | (apply CompanionTheory.RgDs.kTypesAbove_of <;> first | assumption | infer_instance)
