-- Prove2me | solution 1 for GlobalTheory.SmallSecond.ToO.coeff_frob_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:24.965846+00:00
-- url     : https://prove2.me/submissions/36528f2f-c98c-4c38-9d9a-d5892ad6fede

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComb
import Definitions.hex_15.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusCongruenceCombinationOverIntegers
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_SmallSecond_ToO_frob_eq_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SmallSecond GlobalTheory.SmallSecond.ToO
namespace GlobalTheory.SmallSecond.ToO
theorem _root_.solution {Q τ : Type} [CommRing Q] (p : ℕ) (hp : p ≠ 0) (s : Q →+* Q)
    (f : MvPowerSeries τ Q) (β : τ →₀ ℕ) : coeff (p • β) (frob p s f) = s (coeff β f) := by
  rw [frob_eq_expand p hp, coeff_expand_smul, coeff_map]
end GlobalTheory.SmallSecond.ToO
