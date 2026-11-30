-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:22.757457+00:00
-- url     : https://prove2.me/submissions/feb0e6ed-2c36-4201-b070-3314ee652d8f

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_51.hex_55.Thm_GlobalTheory_PDA_Gen_ser_smul
import Theorems.hex_16.hex_19.Thm_GlobalTheory_PDA_Gen_E_zero
import Theorems.hex_42.hex_a2.Thm_GlobalTheory_PDA_Gen_E_add
import Theorems.hex_b7.hex_38.Thm_GlobalTheory_PDA_Gen_E_single
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}
namespace GlobalTheory.PDA.Gen
theorem _root_.solution (h0 : ∀ i, g i 0 = 1)
    (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) (a : B) (c : ι →₀ B) : E g (a • c) = rescale a (E g c) := by
  induction c using Finsupp.induction with
  | zero => rw [smul_zero, E_zero, map_one]
  | single_add i b f _ _ ih =>
    rw [smul_add, Finsupp.smul_single, smul_eq_mul, E_add h0 hm, E_add h0 hm, E_single h0, E_single h0, ih,
      ser_smul, map_mul]
end GlobalTheory.PDA.Gen
