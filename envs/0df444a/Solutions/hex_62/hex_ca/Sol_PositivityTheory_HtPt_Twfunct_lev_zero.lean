-- Prove2me | solution 1 for PositivityTheory.HtPt.Twfunct.lev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:43:38.23355+00:00
-- url     : https://prove2.me/submissions/bece77f2-5884-4110-a347-27cf1c6abcd2

import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHom
import Definitions.hex_fc.hex_00.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twfunct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twfunct
namespace PositivityTheory.HtPt.Twfunct
theorem _root_.solution {La : Type} [AddCommGroup La] (p n : ℕ) : lev p n (0 : La) = 1 := rfl
end PositivityTheory.HtPt.Twfunct
