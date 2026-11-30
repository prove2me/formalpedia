-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.germ_ev_ev_single_point_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:57:21.950377+00:00
-- url     : https://prove2.me/submissions/55f7c97c-3597-4623-a3f0-aec06ddc4449

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev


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
theorem _root_.solution {m n : ℕ} {a : Pt R m d} {b : Fin m → Pt R n d} (ha : Z a) (hb : ZZ b) (f : PS R 1 d) :
    ev b (ev ![a] f) = ev ![evP b a] f := by
  rw [ev_ev (cechDeRhamTotalCocyclesOne ha) hb]; congr 1; funext j; fin_cases j; rfl
end PositivityTheory.HtPt.Ca
