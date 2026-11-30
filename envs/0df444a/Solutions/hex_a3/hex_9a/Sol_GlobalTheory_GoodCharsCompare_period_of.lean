-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.period_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:15.354341+00:00
-- url     : https://prove2.me/submissions/8e9262f9-3676-4a57-a0c5-0ad524a1d529

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_f8.hex_ac.Thm_GlobalTheory_GoodCharsCompare_frobenius_orbit_degreeOverPrimeFieldFbar
import Theorems.hex_76.hex_71.Thm_GlobalTheory_GoodCharsCompare_pow_eq_of_rootC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution (ω : Fbar g →*₀ ℂ) {d : ℕ} (hd : 0 < d) {x y : Fbar g} (hx : x ^ (g ^ d - 1) = 1) {m : ℕ}
    (hm : ω y = rootC (g ^ d - 1) ^ m) : ω x ^ (m * g ^ dg y) = ω x ^ m := by
  refine pow_eq_of_rootC (g := g) hd (by rw [← map_pow, hx, map_one]) ?_
  rw [pow_mul, ← hm, ← map_pow, (frobenius_orbit_degreeOverPrimeFieldFbar y).1]
end GlobalTheory.GoodCharsCompare
