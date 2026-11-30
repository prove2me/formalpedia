-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.LD.zpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:16.250498+00:00
-- url     : https://prove2.me/submissions/a46c73ca-dd80-4780-83cc-44929c9029a7

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP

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
theorem _root_.solution {f : ℂ → ℂ} {L z : ℂ} (hf : LD f L z) (h0 : f z ≠ 0) (k : ℤ) :
    LD (fun w => (-f w) ^ k) (k * L) z := by
  have h1 : -f z ≠ 0 := neg_ne_zero.2 h0
  have := (hasDerivAt_zpow k (-f z) (Or.inl h1)).comp z (HasDerivAt.fun_neg hf)
  refine HasDerivAt.congr_deriv this ?_
  rw [zpow_sub_one₀ h1]; field_simp
end LD
end GlobalTheory.Sieg.DlogOne
