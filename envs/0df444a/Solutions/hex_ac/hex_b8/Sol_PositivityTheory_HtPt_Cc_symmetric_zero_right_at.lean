-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.symmetric_zero_right_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:18:50.422143+00:00
-- url     : https://prove2.me/submissions/ea0a2e01-007e-46da-9da9-db99d4b86a10

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {n : ℕ}
namespace PositivityTheory.HtPt.Cc
theorem _root_.solution {x : Pt R n d} (hx : Z x) : ev ![x, 0] B.sy = 1 := by
  have h := congrArg (ev ![x]) B.symmetry_zero_snd
  (simp (disch := (repeat' (first | assumption | exact ZZ_nil | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | apply ZZ_cons | apply Z_comp1 | apply Z_add))) only [FGLaw.add, ev_mul', ev_one, ev_ev, evV_cons, evV_nil, evalPoints_coordinatePoint, evalPoints_zero, evalPoints_comp, evalPoints_add, Matrix.cons_val] at h)
  exact h
end PositivityTheory.HtPt.Cc
