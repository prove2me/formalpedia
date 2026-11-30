-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.coeff_ev_pow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:56:45.560913+00:00
-- url     : https://prove2.me/submissions/efd9b0ea-3152-42f8-873a-2be138269f6c

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_81.hex_27.Thm_PositivityTheory_HtPt_Cb_coeff_scl
import Theorems.hex_14.hex_1c.Thm_PositivityTheory_HtPt_Cb_ev_pow_one_eq
import Theorems.hex_15.hex_4f.Thm_PositivityTheory_HtPt_Cb_w_ne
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
variable {R : Type} [CommRing R] {d : ℕ} (p : ℕ)
variable [hp : Fact p.Prime]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (g : PS R 1 d) (j : Fin d) :
    coeff (Finsupp.single ((0 : Fin 1), j) p) (ev (n := 1) ![ptPow R d p 0] g) =
      coeff (Finsupp.single ((0 : Fin 1), j) 1) g := by
  rw [← coeff_scl (w_ne p) g, ev_pow_one_eq]
  congr 2
  ext s
  by_cases h : s = (0, j)
  · simp [h]
  · simp [Finsupp.single_eq_of_ne h]
end PositivityTheory.HtPt.Cb
