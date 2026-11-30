-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.cc_d_comp1_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:56.785072+00:00
-- url     : https://prove2.me/submissions/e8942539-d556-4852-8d27-05f4efadad42

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_ed.hex_ba.Thm_PositivityTheory_HtPt_Ca_cc_d_ev
import Theorems.hex_7a.hex_03.Thm_PositivityTheory_HtPt_Ca_lin_one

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
theorem _root_.solution {n : ℕ} (φ : Pt R 1 d) (j k : Fin n) (i l : Fin d) :
    constantCoeff (pderiv R (k, l) (comp1 φ (pt R d j) i)) = if j = k then lin φ 1 i l else 0 := by
  classical
  show constantCoeff (pderiv R (k, l) (ev ![pt R d j] (φ i))) = _
  rw [cc_d_ev (cechDeRhamTotalCocyclesOne (Z_pt j)), lin_one, Fintype.sum_prod_type, Fin.sum_univ_one]
  by_cases h : j = k
  · subst h
    simp [pt, pderiv_X, Pi.single_apply]
  · simp [pt, pderiv_X, Pi.single_apply, h, Ne.symm h]
end PositivityTheory.HtPt.Ca
