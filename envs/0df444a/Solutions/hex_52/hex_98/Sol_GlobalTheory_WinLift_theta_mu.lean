-- Prove2me | solution 1 for GlobalTheory.WinLift.theta_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:27.46747+00:00
-- url     : https://prove2.me/submissions/01080a85-ff14-4e0d-8a12-f2ae3edf55d1

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMixedTsub
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Theorems.hex_24.hex_04.Thm_GlobalTheory_WinLift_root_prim
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu
import Theorems.hex_cd.hex_e4.Thm_GlobalTheory_Sandwich_Model_theta_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.QLog GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory GlobalTheory.WinLift
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p}
namespace GlobalTheory.WinLift
theorem _root_.solution (hv : v.Integers O) (hε : IsPrimitiveSystem ε) :
    WittVector.fontaineTheta O p (Sandwich.mu ε) = 0 :=
  Sandwich.Model.theta_mu hv (root_prim hε)
end GlobalTheory.WinLift
