-- Prove2me | solution 1 for GlobalTheory.WinLift.frob_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:44:21.164819+00:00
-- url     : https://prove2.me/submissions/dbbfea4f-4905-4f07-b3a4-ec9a992b21ac

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMixedTsub
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Theorems.hex_e1.hex_dd.Thm_GlobalTheory_WinLift_frob_teich
import Theorems.hex_c0.hex_dd.Thm_GlobalTheory_WinLift_frob_xi
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
namespace GlobalTheory.WinLift
theorem _root_.solution (ε : PreTilt O p) :
    WittVector.frobenius (Sandwich.mu ε) = WittVector.frobenius (xi ε) * Sandwich.mu ε := by
  rw [frob_xi, Sandwich.mu, geom_sum_mul, map_sub, map_one, frob_teich]
end GlobalTheory.WinLift
