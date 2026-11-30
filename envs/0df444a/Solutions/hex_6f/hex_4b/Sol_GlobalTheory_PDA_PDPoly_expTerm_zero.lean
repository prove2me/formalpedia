-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.expTerm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:37:27.499237+00:00
-- url     : https://prove2.me/submissions/ecf4f3da-e59d-495f-955f-42dd0b575178

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
theorem _root_.solution (Q : PDPoly B) (k : ℕ) : Q.expTerm k 0 = 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [PDPoly.expTerm]
  · ext n
    rw [Q.coeff_expTerm hk, coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Q.e_zero, Nat.uniformBell_zero_left]
    · simp [hn]
end PDPoly
end GlobalTheory.PDA
