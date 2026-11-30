-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.L_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:26.902291+00:00
-- url     : https://prove2.me/submissions/c2663f27-f3e6-4ee2-af9b-a627e3aa7fe5

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators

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
theorem _root_.solution (c c' : ι →₀ B) : L x (c - c') = L x c - L x c' :=
  Finsupp.sum_sub_index (fun _ _ _ ↦ sub_mul _ _ _)
end GlobalTheory.PDA.Gen
