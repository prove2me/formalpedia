-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.generic_frames_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:19:47.783474+00:00
-- url     : https://prove2.me/submissions/00dcb90e-c337-4f8b-b1ae-35379c0b2242

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Theorems.hex_c4.hex_25.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_sum_sq_bound
import Theorems.hex_e7.hex_3a.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_sum_lin_bound
import Theorems.hex_7c.hex_d4.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_coprime_two
import Theorems.hex_d4.hex_5e.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_ord_le_iff
import Theorems.hex_47.hex_42.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_nsmul_iff
import Theorems.hex_82.hex_38.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_le_of_form
import Theorems.hex_c4.hex_f4.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_modulus
import Theorems.hex_20.hex_10.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_square_term_le
import Theorems.hex_31.hex_06.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_linear_term_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace PrimeReciprocalSums
end PrimeReciprocalSums
open PrimeReciprocalSums
open Classical in

private theorem small_order_prime_bounds (e : ℕ) (he : 2 ≤ e) (n : ℕ) (hn : n = 2 ^ e) :
  (∀ l : ℕ, l.Prime → l ≠ 2 → ∀ j : ℕ, j ≤ e →
    ((2 ^ j : ℕ) • hOf e l = 0 ↔
      ((l : ZMod (4 * n / 2 ^ j)) = 1 ∨ (l : ZMod (4 * n / 2 ^ j)) = -1))) ∧
  (∀ J : ℝ, 1 ≤ J → ∀ l : ℕ, l.Prime → l ≠ 2 → (ordH (hOf e l) : ℝ) ≤ J →
    4 * (n : ℝ) / J - 1 ≤ l) ∧
  (∀ J : ℝ, 1 ≤ J → ∀ S : Finset ℕ,
    (∀ l ∈ S, l.Prime ∧ l ≠ 2 ∧ (ordH (hOf e l) : ℝ) ≤ J) →
    ∑ l ∈ S, Real.log l / (l : ℝ) ^ 2 ≤ 100 * J ^ 2 * Real.log n / (n : ℝ) ^ 2) ∧
  (∀ J : ℝ, 1 ≤ J → ∀ Y : ℝ,
    ∑ l ∈ (Finset.range (⌊Y⌋₊ + 1)).filter
        (fun l => l.Prime ∧ l ≠ 2 ∧ (ordH (hOf e l) : ℝ) ≤ J),
      Real.log l / (l : ℝ) ≤ 100 * J * Real.log ((n : ℝ) * Y) ^ 2 / n) := by
  subst hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl h2 j hj
    have hc := coprime_two hl h2
    have hm : 4 * 2 ^ e / 2 ^ j = 2 ^ (e + 2 - j) := by
      rw [show 4 * 2 ^ e = 2 ^ (e + 2) by ring, Nat.pow_div (by omega) (by norm_num)]
    rw [hm, nsmul_iff e l j hc, ord_le_iff e l j hc]
  · intro J hJ l hl h2 hord
    obtain ⟨m, hm4, -, hmJ, hmod⟩ := modulus e J hJ
    have h1 := le_of_form m l hl.two_le (hmod l hl h2 hord)
    have h1' : (m : ℝ) ≤ l + 1 := by exact_mod_cast h1
    have hJ0 : 0 < J := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hJ0]
    nlinarith [mul_le_mul_of_nonneg_right h1' hJ0.le]
  · intro J hJ S hS
    obtain ⟨m, hm4, hmle, hmJ, hmod⟩ := modulus e J hJ
    have h1 := sum_sq_bound m hm4 S
      (fun l hl => ⟨(hS l hl).1.two_le, hmod l (hS l hl).1 (hS l hl).2.1 (hS l hl).2.2⟩)
    exact le_trans h1 (square_term_le e he m hm4 hmle J hJ hmJ)
  · intro J hJ Y
    obtain ⟨m, hm4, hmle, hmJ, hmod⟩ := modulus e J hJ
    rcases lt_or_ge Y 3 with hY | hY
    · have h0 : ∑ l ∈ (Finset.range (⌊Y⌋₊ + 1)).filter
          (fun l => l.Prime ∧ l ≠ 2 ∧ (ordH (hOf e l) : ℝ) ≤ J), Real.log l / (l : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        rw [Finset.mem_filter, Finset.mem_range] at hl
        have hfl : ⌊Y⌋₊ < 3 := by
          rw [Nat.floor_lt' (by norm_num)]
          exact_mod_cast hY
        have h2 := hl.2.1.two_le
        have : l = 2 := by omega
        exact absurd this hl.2.2.1
      rw [h0]
      have hn0 : (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) := by positivity
      apply div_nonneg _ hn0.le
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    · have hN : 1 ≤ ⌊Y⌋₊ := by
        rw [Nat.one_le_floor_iff]
        linarith
      have hNY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
      have h1 := sum_lin_bound m hm4 ((Finset.range (⌊Y⌋₊ + 1)).filter
          (fun l => l.Prime ∧ l ≠ 2 ∧ (ordH (hOf e l) : ℝ) ≤ J)) ⌊Y⌋₊ Y hN hNY (fun l hl => by
        rw [Finset.mem_filter, Finset.mem_range] at hl
        exact ⟨hl.2.1.two_le, by omega, hmod l hl.2.1 hl.2.2.1 hl.2.2.2⟩)
      exact le_trans h1 (linear_term_le e he m hm4 J Y hJ hY hmJ)
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) : Conclusion4 D 100 :=
  small_order_prime_bounds D.R.e D.host.two_le_e (2 ^ D.R.e) rfl
end Formalism.MainNotions.UnusedSlot33
