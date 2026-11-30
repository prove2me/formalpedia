-- Prove2me | solution 1 for GlobalTheory.NormSign.no_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:17.702575+00:00
-- url     : https://prove2.me/submissions/6b360205-54c9-4b85-b1c8-95c6980e996d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Theorems.hex_a0.hex_02.Thm_GlobalTheory_NormSign_descent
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
theorem _root_.solution {q d : ℕ} [Fact d.Prime] (h : HostHyp q d) {m : ℕ} (hm : EvenSq d m) (A W : ℚ) :
    W ^ 2 ≠ q * d * (A ^ 2 + 4 * m) := by
  obtain ⟨hq, hd, hq8, hd16, -⟩ := h
  obtain ⟨k, u, rfl, hu⟩ := hm
  intro hW
  have hns : ¬ IsSquare (-((u : ℤ) : ZMod d)) := by
    rw [← quadraticChar_neg_one_iff_not_isSquare, ← neg_one_mul, map_mul, quadraticChar_neg_one' (by omega)]
    push_cast
    rw [hu]; norm_num
  have key := descent hq (by omega) hns _ (2 * q * d * d ^ k * A.den * W.den) (q * d * A.num * W.den)
    (W.num * A.den) rfl (by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← Rat.mul_den_eq_num A, ← Rat.mul_den_eq_num W]
      push_cast at hW
      linear_combination (-(q * d * A.den ^ 2 * W.den ^ 2 : ℚ)) * hW)
  have h1 := hq.pos
  have h2 := hd.pos
  have h3 := A.den_pos
  have h4 := W.den_pos
  have : (0 : ℤ) < 2 * q * d * d ^ k * A.den * W.den := by positivity
  omega
end GlobalTheory.NormSign
