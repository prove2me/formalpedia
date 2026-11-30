-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.e_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:12.180924+00:00
-- url     : https://prove2.me/submissions/fb9cc5f9-e4a0-4e04-a86f-3d724f664673

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_26.hex_63.Thm_GlobalTheory_PDA_uniformBell_mul_uniformBell
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    Q.e m ^ n = ((n.factorial * n.uniformBell m : ℕ) : Q.P) * Q.e (n * m) := by
  induction n with
  | zero => simp [Q.e_zero, Nat.uniformBell_zero_left]
  | succ n ih =>
    have h := uniformBell_mul_uniformBell n 1 m hm
    simp only [Nat.uniformBell_one_left, one_mul, mul_one, Nat.choose_succ_self_right] at h
    rw [pow_succ, ih, mul_assoc, Q.e_mul, ← mul_assoc, ← Nat.cast_mul, Nat.succ_mul]
    congr 2
    rw [Nat.factorial_succ, mul_assoc, h]; ring
end PDPoly
end GlobalTheory.PDA
