-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.pow_one_series_in_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:40:40.186757+00:00
-- url     : https://prove2.me/submissions/9b9516b8-23d5-48d6-aec6-4f5bc43c1d19

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_1d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormula
import Theorems.hex_6b.hex_09.Thm_PositivityTheory_HtPt_Cb_first_power_char_p
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ g : PS R 2 d, AxOne g ∧ pow1 B p = ev (n := 2) ![ptPow R d p 0, pt R d 1] g ∧ bil g 1 1 = am B p :=
  PositivityTheory.HtPt.Cb.first_power_char_p
end GlobalTheory.CompanionTheory.Ar.Conj
