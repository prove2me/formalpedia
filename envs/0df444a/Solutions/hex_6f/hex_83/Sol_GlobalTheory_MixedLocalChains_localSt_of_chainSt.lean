-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.localSt_of_chainSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T05:06:29.502561+00:00
-- url     : https://prove2.me/submissions/af99d2f2-77dc-46e8-a8d8-f94eb46288b8

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
import Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteOfChain
import Definitions.hex_84.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStatementOfChain
import Theorems.hex_88.hex_96.Thm_GlobalTheory_MixedLocalChains_exists_period_localFin_imp_local
import Theorems.hex_77.hex_59.Thm_GlobalTheory_T_local_finite_of_chain
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
set_option autoImplicit false
namespace GlobalTheory.MixedLocalChains
theorem _root_.solution : ChainSt → LocalSt := by
  intro h D O hc p _ h2 hu hl W hW jc hpin z
  obtain ⟨o, -, hper, himp⟩ := exists_period_localFin_imp_local D p
  exact himp _ _ _ (GlobalTheory.T.local_finite_of_chain _ _ _ _ _ _ _ _ _ hW z jc o hper (h D O hc p h2 hu hl W hW jc hpin z o))
end GlobalTheory.MixedLocalChains
