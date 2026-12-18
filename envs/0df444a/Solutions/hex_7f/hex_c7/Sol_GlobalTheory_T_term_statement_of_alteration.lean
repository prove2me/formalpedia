-- Prove2me | solution 1 for GlobalTheory.T.term_statement_of_alteration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T07:39:50.571518+00:00
-- url     : https://prove2.me/submissions/4146ce0c-fa0a-41c9-9e77-774c07bba033

import Mathlib
import Definitions.hex_54.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermStatementOfAlteration
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermStatementOfAlterationStatement
import Theorems.hex_25.hex_10.Thm_GlobalTheory_MixedLocalChains_TermPf_termSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.RegularAlteration → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → TermSt := by
  first | exact @GlobalTheory.MixedLocalChains.TermPf.termSt_holds | exact GlobalTheory.MixedLocalChains.TermPf.termSt_holds | (intros; apply GlobalTheory.MixedLocalChains.TermPf.termSt_holds <;> assumption)
end _root_.GlobalTheory.T
