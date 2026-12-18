-- Prove2me | solution 1 for GlobalTheory.T.vanishing_everywhere_of_regular_alteration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T06:50:42.508014+00:00
-- url     : https://prove2.me/submissions/e85781af-b728-4245-9822-14e51c6305ec

import Mathlib
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_5b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlterationStatement
import Theorems.hex_88.hex_ee.Thm_GlobalTheory_TwoLat_Gen_vanishOn_of_regFlagged


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TwoLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → VanishOn RegFlagged → VanishOn fun _ _ _ _ _ _ => True := by
  first | exact @GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged | exact GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged | (intros; apply GlobalTheory.TwoLat.Gen.vanishOn_of_regFlagged <;> assumption)
end _root_.GlobalTheory.T
