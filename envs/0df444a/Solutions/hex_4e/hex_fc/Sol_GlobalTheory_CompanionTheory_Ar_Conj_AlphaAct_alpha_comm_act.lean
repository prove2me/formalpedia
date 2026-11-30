-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct.alpha_comm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:46.975383+00:00
-- url     : https://prove2.me/submissions/04a5fafd-6fb2-46f4-b1a2-b80dede5f6ac

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Definitions.hex_4f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobenius
import Theorems.hex_b0.hex_40.Thm_PositivityTheory_HtPt_Cb_alpha_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (a : O) (u : Fin d → R), alpha B p (((rho B a).map (· ^ p)).mulVec u) = rhoH B a (alpha B p u) :=
  @PositivityTheory.HtPt.Cb.alpha_act
end GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct
