-- Prove2me | solution 1 for GlobalTheory.NormSign.card_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:11.789831+00:00
-- url     : https://prove2.me/submissions/ad3e9b61-65aa-4325-85e9-3f9547f39833

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Theorems.hex_f1.hex_4a.Thm_P2M_GlobalTheory_NormSign_quadraticChar_neg_one__b799ae4fa0cd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign
namespace GlobalTheory.NormSign
theorem _root_.solution {l : ℕ} [Fact l.Prime] (hl : l % 4 = 3) {F : Type} [Field F] [Fintype F]
    (h2 : ringChar F ≠ 2) (hF : ringChar F ≠ l) {b : F} (hb : b ^ 2 = -(l : F)) :
    quadraticChar (ZMod l) (Fintype.card F) = 1 := by
  have hl2 : ringChar (ZMod l) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h := quadraticChar_card_card hl2 (F' := F) h2 (by rwa [ZMod.ringChar_zmod_n])
  rw [h, quadraticChar_neg_one' hl, ZMod.card]
  have hl0 : (l : F) ≠ 0 := by
    intro h0
    have := (ringChar.spec F l).1 h0
    exact hF ((Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F (ringChar F)) Fact.out).1 this)
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hl0
    linear_combination hb
  have : (((-1 : ℤ) : F) * (l : F)) = b ^ 2 := by rw [hb]; push_cast; ring
  rw [this]
  exact quadraticChar_sq_one' hb0
end GlobalTheory.NormSign
