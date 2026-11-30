-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.LD.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:52.177429+00:00
-- url     : https://prove2.me/submissions/1d030570-5139-498d-b1f7-333d9a51617f

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_Sieg_DlogOne_LD_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.DlogOne
namespace GlobalTheory.Sieg.DlogOne
namespace LD
theorem _root_.solution {f g : ℂ → ℂ} {L M z : ℂ} (hf : LD f L z) (hg : LD g M z) (h0 : g z ≠ 0) :
    LD (fun w => f w / g w) (L - M) z := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul (hg.inv h0)
end LD
end GlobalTheory.Sieg.DlogOne
