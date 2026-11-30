-- Prove2me | solution 1 for GlobalTheory.PDivLat.ghost_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:15.77617+00:00
-- url     : https://prove2.me/submissions/3b413048-8959-4729-bfd7-e7d2dc08e226

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_cb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfGhostThetaFrobIterValuesXiMuPadic
import Theorems.hex_58.hex_87.Thm_GlobalTheory_PDivLat_frobenius_iterate_teichmuller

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
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open WittVector
open GlobalTheory GlobalTheory.PDivLat
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.PDivLat
theorem _root_.solution (n : ℕ) (x : PreTilt O p) :
    ghost p O n (teichmuller p x) = x.untilt ^ p ^ n := by
  rw [ghost, frobenius_iterate_teichmuller, fontaineTheta_teichmuller, map_pow]
end GlobalTheory.PDivLat
