-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.first_power_char_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:32:08.924502+00:00
-- url     : https://prove2.me/submissions/c4495335-27ed-49c0-ad6a-182d5ae6b349

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_9c.hex_e6.Thm_PositivityTheory_HtPt_Cb_deriv_first_power_char_p
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_0d.hex_d0.Thm_PositivityTheory_HtPt_Cb_bil_ev_pow_two
import Theorems.hex_9a.hex_10.Thm_PositivityTheory_HtPt_Cb_ep_ptPow
import Theorems.hex_3c.hex_32.Thm_PositivityTheory_HtPt_Cb_ev_pow_inj
import Theorems.hex_bb.hex_a6.Thm_PositivityTheory_HtPt_Cb_first_power_zero_left
import Theorems.hex_5e.hex_31.Thm_PositivityTheory_HtPt_Cb_first_power_zero_right
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_9b.hex_a9.Thm_PositivityTheory_HtPt_Cb_series_in_p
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
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ g : PS R 2 d, AxOne g ∧ pow1 B p = ev (n := 2) ![ptPow R d p 0, pt R d 1] g ∧ bil g 1 1 = am B p := by
  intro R _ p _ _ d O _ _ B
  obtain ⟨g, hg⟩ := (series_in_p R p d).2 (pow1 B p) (fun j => deriv_first_power_char_p B p j)
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  refine ⟨g, And.intro ?_ ?_, hg, ?_⟩
  · have hb : ZZ (n := 1) ![(0 : Pt R 1 d), pt R d 0] := ZZ_cons Z_zero (ZZ_cons (Z_pt 0) ZZ_nil)
    have e := congrArg (ev ![(0 : Pt R 1 d), pt R d 0]) hg
    rw [first_power_zero_left B (Z_pt 0), ev2 hb (Z_ptPow p 0) (Z_pt 1), ep_ptPow p hb, ep_pt hb] at e
    refine Eq.trans ?_ e.symm
    congr 1
    funext k i
    fin_cases k
    · simp [(Fact.out : p.Prime).ne_zero]
    · rfl
  · have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
    have e := congrArg (ev ![pt R d 0, (0 : Pt R 1 d)]) hg
    rw [first_power_zero_right B (Z_pt 0), ev2 hb (Z_ptPow p 0) (Z_pt 1), ep_ptPow p hb, ep_pt hb] at e
    apply ev_pow_inj p
    rw [ev2 hq (Z_pt 0) Z_zero, ep_pt hq, ep_zero hq, ev_one, e]
    congr 1
  · rw [← bil_ev_pow_two p g, ← hg]
    rfl
end PositivityTheory.HtPt.Cb
