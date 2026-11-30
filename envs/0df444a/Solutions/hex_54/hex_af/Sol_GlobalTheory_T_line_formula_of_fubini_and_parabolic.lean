-- Prove2me | solution 1 for GlobalTheory.T.line_formula_of_fubini_and_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:47.824284+00:00
-- url     : https://prove2.me/submissions/2bcf8550-ef24-471f-b8cc-ce70aae6ab00

import Mathlib
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_a9.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolicStatement
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_CompanionTheory_RgLineFormula_lineFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.S.Fub2 → CompanionTheory.RgExh.Dec.N.S.LineFacts → CompanionTheory.RgExh.Dec.N.S.PSubEq → CompanionTheory.RgExh.Dec.L.LineFormula := by
  first | exact @GlobalTheory.CompanionTheory.RgLineFormula.lineFormula | exact GlobalTheory.CompanionTheory.RgLineFormula.lineFormula | (intros; apply GlobalTheory.CompanionTheory.RgLineFormula.lineFormula <;> assumption)
end _root_.GlobalTheory.T
