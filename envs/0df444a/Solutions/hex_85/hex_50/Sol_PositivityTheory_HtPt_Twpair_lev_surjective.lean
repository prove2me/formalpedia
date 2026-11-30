-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.lev_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:48:14.568153+00:00
-- url     : https://prove2.me/submissions/af00b17c-4e8b-4c87-a49f-5a659a7e0fd8

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {La : Type} [AddCommGroup La]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution (p n : ℕ) : Function.Surjective (lev p n : La → LevGrp La p n) := fun t => by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ t.toAdd
  exact ⟨a, congrArg Multiplicative.ofAdd ha⟩
end PositivityTheory.HtPt.Twpair
