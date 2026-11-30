-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:38:30.374693+00:00
-- url     : https://prove2.me/submissions/d1483466-c933-42e1-9706-d43401855139

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (f : ℕ) (hc : Fintype.card F = p ^ f) : Module.finrank (ZMod p) F = f := by
  have hcard : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rwa [ZMod.card] at this
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hcard.symm.trans hc)
end PositivityTheory.HtPt.Rb
