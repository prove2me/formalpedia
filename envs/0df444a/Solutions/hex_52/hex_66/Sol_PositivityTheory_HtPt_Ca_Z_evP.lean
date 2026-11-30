-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.Z_evP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:45:56.521892+00:00
-- url     : https://prove2.me/submissions/d6c75f40-37fe-4582-beb9-c9d3f3aaab27

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {m n : ℕ} {b : Fin m → Pt R n d} (hb : ZZ b) {a : Pt R m d} (ha : Z a) : Z (evP b a) := by
  intro i
  exact (cc_ev hb (a i)).trans (ha i)
end PositivityTheory.HtPt.Ca
