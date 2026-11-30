-- Prove2me | solution 1 for GlobalTheory.T.agreement_of_polynomial_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:19:03.276245+00:00
-- url     : https://prove2.me/submissions/4c998ad4-7b6a-493d-8790-948b9ff771ed

import Mathlib
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_ab.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamiliesStatement
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_Mean4O_agree_of_families


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y), (∀ c, (T.F c).FamR Y.j) → (∀ c, (T.F c).FamS) → TiePs T A → TieM T A → Agree A := by
  first | exact @GlobalTheory.Mean4O.agree_of_families | exact GlobalTheory.Mean4O.agree_of_families | (intros; apply GlobalTheory.Mean4O.agree_of_families <;> assumption)
end _root_.GlobalTheory.T
