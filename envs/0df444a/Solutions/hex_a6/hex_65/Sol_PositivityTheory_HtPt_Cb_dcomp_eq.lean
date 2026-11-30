-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.dcomp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:27.316648+00:00
-- url     : https://prove2.me/submissions/621e590d-ff79-448a-aaa3-abc262d5bda8

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_fe.hex_11.Thm_PositivityTheory_HtPt_Cb_d1
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (s : Fin n) (φ : Pt R 1 d) (j c : Fin d) :
    pderiv R (s, j) (comp1 φ (pt R d s) c) = ev ![pt R d s] (pderiv R ((0 : Fin 1), j) (φ c)) := by
  show pderiv R (s, j) (ev ![pt R d s] (φ c)) = _
  rw [d1 (Z_pt s)]
  simp [dpt]
end PositivityTheory.HtPt.Cb
