-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:34:39.606747+00:00
-- url     : https://prove2.me/submissions/24ef595a-ee8c-4df1-a613-33fb5342c0e3

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_3a.hex_f2.Thm_GlobalTheory_PDA_Gen_ser_zero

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
theorem _root_.solution (h0 : ∀ i, g i 0 = 1) (i : ι) (a : B) : E g (Finsupp.single i a) = ser (g i) a :=
  Finsupp.prod_single_index (ser_zero (h0 i))
end GlobalTheory.PDA.Gen
