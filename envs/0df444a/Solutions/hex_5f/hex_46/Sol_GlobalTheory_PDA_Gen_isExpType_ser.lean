-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.isExpType_ser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:52.090855+00:00
-- url     : https://prove2.me/submissions/db7aaf0c-efd2-4313-a79a-f11b849016a9

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
namespace GlobalTheory.PDA.Gen
theorem _root_.solution {g : ℕ → B} (hm : ∀ m n, g m * g n = ((m + n).choose m : B) * g (m + n)) (a : B) :
    IsExpType (ser g a) := by
  intro m n
  simp only [ser, coeff_mk]
  calc a ^ m * g m * (a ^ n * g n) = a ^ (m + n) * (g m * g n) := by ring
    _ = _ := by rw [hm]; ring
end GlobalTheory.PDA.Gen
