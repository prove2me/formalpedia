-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.N.S.line_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:32.778921+00:00
-- url     : https://prove2.me/submissions/3966b2eb-0c41-4533-ba42-b1a44c3afae0

import Definitions.hex_42.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEqualityStatement
import Definitions.hex_65.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFactsStatement
import Definitions.hex_7b.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FubiniParabolicMultipleStatement
import Definitions.hex_a9.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolicStatement
import Definitions.hex_a7.hex_75.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFinal
import Theorems.hex_6d.hex_42.Thm_GlobalTheory_T_FubiniParabolicMultiple
import Theorems.hex_5f.hex_6b.Thm_GlobalTheory_T_ParabolicSubgroupEquality
import Theorems.hex_54.hex_af.Thm_GlobalTheory_T_line_formula_of_fubini_and_parabolic
import Theorems.hex_85.hex_5b.Thm_GlobalTheory_T_rgExh_lineFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N CompanionTheory.RgExh.Dec.N.S
namespace CompanionTheory.RgExh.Dec.N.S
theorem _root_.solution : CompanionTheory.RgExh.Dec.L.LineFormula := GlobalTheory.T.line_formula_of_fubini_and_parabolic GlobalTheory.T.FubiniParabolicMultiple GlobalTheory.T.rgExh_lineFacts GlobalTheory.T.ParabolicSubgroupEquality
end CompanionTheory.RgExh.Dec.N.S
