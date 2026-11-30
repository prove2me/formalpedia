-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.coeff_scl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:49:24.102456+00:00
-- url     : https://prove2.me/submissions/3a73ef52-f937-44af-bf61-19bd6f852e9b

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_0d.hex_83.Thm_PositivityTheory_HtPt_Cb_scl_inj
import Theorems.hex_10.hex_0c.Thm_PositivityTheory_HtPt_Cb_hasSubst_w
import Theorems.hex_3e.hex_6b.Thm_PositivityTheory_HtPt_Cb_prod_w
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
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution {w : σ → ℕ} (hw : ∀ s, w s ≠ 0) (g : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    coeff (scl w m) (subst (fun s => (X s : MvPowerSeries σ R) ^ w s) g) = coeff m g := by
  classical
  rw [coeff_subst (hasSubst_w hw), finsum_eq_single _ m]
  · simp [prod_w]
  · intro m' h
    rw [prod_w, coeff_monomial, if_neg ((scl_inj hw).ne h.symm), smul_zero]
end PositivityTheory.HtPt.Cb
