-- Prove2me | solution 1 for GlobalTheory.sub_one_le_two_mul_sub_one_mul_factorization_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:23.822806+00:00
-- url     : https://prove2.me/submissions/119f9796-d2f3-484e-9bf8-6a762131699f

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {p B : ℕ} (hp : p.Prime)
    (hpB : p ≤ B) :
    (B : ℝ) - 1 ≤ 2 * (((p : ℝ) - 1) * ((B.factorial.factorization p : ℕ) : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (p - 1) * padicValNat p B.factorial = B - (Nat.digits p B).sum :=
    sub_one_mul_padicValNat_factorial B
  have hp2 : 2 ≤ p := hp.two_le
  have hB : 0 < B := by omega
  have h2 : (Nat.digits p B).sum ≤ B % p + B / p := by
    rw [Nat.digits_def' (by omega) hB, List.sum_cons]
    exact Nat.add_le_add_left (Nat.digit_sum_le _ _) _
  have h3 : B % p + p * (B / p) = B := Nat.mod_add_div B p
  have h4 : B % p < p := Nat.mod_lt _ (by omega)
  have h5 : 1 ≤ B / p := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have h6 : m ≤ m * (B / (m + 2)) := Nat.le_mul_of_pos_right _ h5
  have h7 : 2 * (Nat.digits (m + 2) B).sum ≤ B + 1 := by nlinarith
  rw [Nat.factorization_def _ hp]
  have h8 : B ≤ 2 * ((m + 1) * padicValNat (m + 2) B.factorial) + 1 := by
    have : m + 2 - 1 = m + 1 := by omega
    rw [this] at h1
    omega
  have h9 : (B : ℝ) ≤ 2 * (((m : ℝ) + 1) * (padicValNat (m + 2) B.factorial : ℝ)) + 1 := by
    exact_mod_cast h8
  push_cast
  linarith
end GlobalTheory
