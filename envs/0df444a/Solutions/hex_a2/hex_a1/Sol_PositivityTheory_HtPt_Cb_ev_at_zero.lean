-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.ev_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:55.453086+00:00
-- url     : https://prove2.me/submissions/5070aff0-8406-43a0-9929-4b1915cabde0

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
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
theorem _root_.solution (f : PS R 1 d) : ev ![(0 : Pt R n d)] f = C (constantCoeff f) := by
  ext e
  have ha : HasSubst (fun q : Fin 1 × Fin d => (![(0 : Pt R n d)] q.1 q.2)) :=
    hasSubst_ev _ (by intro j i; simp)
  rw [ev, coeff_subst ha, finsum_eq_single _ 0]
  · simp [coeff_C, coeff_one]
  · intro d' hd'
    obtain ⟨s, hs⟩ : ∃ s, d' s ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hd' (Finsupp.ext hcon)
    have hz : (![(0 : Pt R n d)] s.1 s.2) ^ d' s = 0 := by simp [zero_pow hs]
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) hz]
    simp
end PositivityTheory.HtPt.Cb
