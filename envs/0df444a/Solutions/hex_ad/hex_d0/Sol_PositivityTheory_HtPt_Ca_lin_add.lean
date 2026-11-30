-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.lin_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:19.677359+00:00
-- url     : https://prove2.me/submissions/010c28c0-8398-40c7-9953-515291817fc0

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_ed.hex_ba.Thm_PositivityTheory_HtPt_Ca_cc_d_ev
import Theorems.hex_f3.hex_2b.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesTwo
import Theorems.hex_be.hex_d5.Thm_PositivityTheory_HtPt_Ca_coeff_single_one
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (G : FGLaw R d) {a b : Pt R 1 d} (ha : Z a) (hb : Z b) :
    lin (G.add a b) 1 = lin a 1 + lin b 1 := by
  have hF1 : ∀ i l, constantCoeff (pderiv R ((1 : Fin 2), l) (G.F i)) = if i = l then 1 else 0 := by
    intro i l
    have h := coeff_ev_zero_left (G.F i) (Finsupp.single ((0 : Fin 1), l) 1)
    rw [G.unit i, Finsupp.embDomain_single, coeff_X] at h
    rw [← coeff_single_one]
    refine h.symm.trans ?_
    by_cases h' : i = l
    · subst h'
      simp
    · simp [Finsupp.single_eq_single_iff, Ne.symm h', h']
  have hF0 : ∀ i l, constantCoeff (pderiv R ((0 : Fin 2), l) (G.F i)) = if i = l then 1 else 0 := by
    intro i l
    have h2 := coeff_ev_swap' (G.F i) (Finsupp.single ((0 : Fin 2), l) 1)
    rw [G.comm i, Finsupp.embDomain_single] at h2
    rw [← coeff_single_one, h2, ← hF1 i l, coeff_single_one]
    rfl
  ext i j
  simp only [Matrix.add_apply, lin, FGLaw.add, addOf]
  rw [coeff_single_one, coeff_single_one, coeff_single_one, cc_d_ev (cechDeRhamTotalCocyclesTwo ha hb),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [hF0, hF1]
end PositivityTheory.HtPt.Ca
