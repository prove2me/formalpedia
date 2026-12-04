-- Prove2me | solution 1 for GlobalTheory.T.ainfSquareZeroFrame_reflTransGen_cyclic_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:39.365064+00:00
-- url     : https://prove2.me/submissions/2ad79073-2826-44a1-b760-2ab9376733e4

import Mathlib
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_27.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChainStatement
import Theorems.hex_22.hex_4f.Thm_GlobalTheory_BChain_reflTransGen_isStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, Relation.ReflTransGen (fun N N' : Ideal F.B => IsStep p F.θ N' N) ⊤ (Ideal.span {(p : F.B)}) := by
  first | exact @GlobalTheory.BChain.reflTransGen_isStep | exact GlobalTheory.BChain.reflTransGen_isStep | (intros; apply GlobalTheory.BChain.reflTransGen_isStep <;> assumption)
end _root_.GlobalTheory.T
