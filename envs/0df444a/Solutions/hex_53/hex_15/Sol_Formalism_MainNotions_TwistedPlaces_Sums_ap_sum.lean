-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.ap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:05.894885+00:00
-- url     : https://prove2.me/submissions/6917b724-9afc-4202-ad13-54d79ece896b

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_ed.hex_eb.Thm_Formalism_MainNotions_TwistedPlaces_Sums_logAddTwoDivSelf_nonneg
import Theorems.hex_78.hex_7e.Thm_Formalism_MainNotions_TwistedPlaces_Sums_tele_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (S : Finset ℕ) (u0 M : ℕ) (hu : 1 ≤ u0) (hM : 1 ≤ M)
    (hS : ∀ l ∈ S, ∃ j : ℕ, l = u0 + j * M) :
    ∑ l ∈ S, Real.log l / (l : ℝ) ^ 2 ≤ Real.log u0 / (u0 : ℝ) ^ 2 + frobeniusStickelbergerDetMulSigmaCube u0 / M := by
  classical
  set N := S.sup id with hN
  have hsub : S ⊆ (Finset.range (N + 1)).image (fun j => u0 + j * M) := by
    intro l hl
    obtain ⟨j, rfl⟩ := hS _ hl
    rw [Finset.mem_image]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_range]
    have h1 : u0 + j * M ≤ N := Finset.le_sup (f := id) hl
    have h2 : j ≤ j * M := Nat.le_mul_of_pos_right j hM
    omega
  have hinj : Set.InjOn (fun j => u0 + j * M) ↑(Finset.range (N + 1)) := by
    intro a _ b _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  have hu' : (1 : ℝ) ≤ u0 := by exact_mod_cast hu
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  calc ∑ l ∈ S, Real.log l / (l : ℝ) ^ 2
      ≤ ∑ l ∈ (Finset.range (N + 1)).image (fun j => u0 + j * M), Real.log l / (l : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro l _ _
        have := Real.log_natCast_nonneg l
        positivity
    _ = ∑ j ∈ Finset.range (N + 1), Real.log ((u0 + j * M : ℕ) : ℝ) / ((u0 + j * M : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj]
    _ = ∑ j ∈ Finset.range N, Real.log ((u0 : ℝ) + ((j : ℝ) + 1) * M) / ((u0 : ℝ) + ((j : ℝ) + 1) * M) ^ 2
          + Real.log u0 / (u0 : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ']
        push_cast
        simp
    _ ≤ (frobeniusStickelbergerDetMulSigmaCube u0 - frobeniusStickelbergerDetMulSigmaCube (u0 + (N : ℝ) * M)) / M + Real.log u0 / (u0 : ℝ) ^ 2 := by
        have := tele_le (u0 : ℝ) (M : ℝ) hu' hM' N
        linarith
    _ ≤ Real.log u0 / (u0 : ℝ) ^ 2 + frobeniusStickelbergerDetMulSigmaCube u0 / M := by
        have h0 : 0 ≤ frobeniusStickelbergerDetMulSigmaCube (u0 + (N : ℝ) * M) := logAddTwoDivSelf_nonneg (by
          have : (0:ℝ) ≤ (N : ℝ) * M := by positivity
          linarith)
        have : (frobeniusStickelbergerDetMulSigmaCube u0 - frobeniusStickelbergerDetMulSigmaCube (u0 + (N : ℝ) * M)) / M ≤ frobeniusStickelbergerDetMulSigmaCube u0 / M :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith
end Formalism.MainNotions.TwistedPlaces.Sums
