-- Prove2me | solution 1 for GlobalTheory.ThZero.ee_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:24:10.242283+00:00
-- url     : https://prove2.me/submissions/be34229d-1d1e-4d83-9006-a5f494190fdc

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.ThZero
namespace GlobalTheory.ThZero
theorem _root_.solution (a : ℂ) : ee (-a) = (ee a)⁻¹ := by
  simp only [ee, mul_neg, Complex.exp_neg]
end GlobalTheory.ThZero
