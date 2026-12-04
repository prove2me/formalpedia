-- Prove2me | solution 1 for GlobalTheory.PDivGroup.verschiebung_app_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:48.24885+00:00
-- url     : https://prove2.me/submissions/12b75b91-2dab-427b-be3d-8399471a6382

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_fd.hex_94.Thm_GlobalTheory_PDiv_dUnit_pow_prime
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_PDivGroup_frobTwistDual_verschiebung
import Theorems.hex_5e.hex_68.Thm_GlobalTheory_PDivGroup_frobTwist_ext_dual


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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution (n : ℕ) {b : G.A n} (hb : cobOne R _ b = 0) :
    (verschiebung h G).app n b = 0 :=
  frobTwist_ext_dual h n fun χ => by
    rw [frobTwistDual_verschiebung, map_zero, ← primTangent_d ⟨b, hb⟩, dUnit_pow_prime h, map_zero]
end GlobalTheory.PDivGroup
