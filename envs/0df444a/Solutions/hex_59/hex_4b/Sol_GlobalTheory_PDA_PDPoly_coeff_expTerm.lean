-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.coeff_expTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:28:34.379098+00:00
-- url     : https://prove2.me/submissions/fa1f1b4e-8b57-443c-805c-f7a50d0e0af8

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_PDA_PDPoly_expTerm_of_ne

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) {k : ℕ} (hk : k ≠ 0) (b : B) (n : ℕ) :
    coeff n (Q.expTerm k b) = algebraMap B Q.P b ^ n * ((n.uniformBell k : Q.P) * Q.e (n * k)) := by
  rw [Q.expTerm_of_ne hk, coeff_mk]
end PDPoly
end GlobalTheory.PDA
