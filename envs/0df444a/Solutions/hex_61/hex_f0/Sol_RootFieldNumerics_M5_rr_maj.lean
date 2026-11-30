-- Prove2me | solution 1 for RootFieldNumerics.M5.rr_maj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:58:48.072709+00:00
-- url     : https://prove2.me/submissions/3578ed22-9118-4e83-812c-c4b42c247f42

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Theorems.hex_ca.hex_15.Thm_RootFieldNumerics_M5_Maj_mono
import Theorems.hex_78.hex_80.Thm_RootFieldNumerics_M5_Maj_zero
import Theorems.hex_a9.hex_29.Thm_RootFieldNumerics_M5_Maj_one
import Theorems.hex_92.hex_f7.Thm_RootFieldNumerics_M5_Maj_add
import Theorems.hex_c4.hex_2b.Thm_RootFieldNumerics_M5_Maj_sub
import Theorems.hex_8c.hex_ec.Thm_RootFieldNumerics_M5_Maj_mul
import Theorems.hex_17.hex_31.Thm_RootFieldNumerics_M5_rr_small
import Theorems.hex_c1.hex_5b.Thm_RootFieldNumerics_M5_rr_coeff_succ
import Theorems.hex_f9.hex_82.Thm_RootFieldNumerics_M5_rr_coeff_zero
import Theorems.hex_35.hex_f8.Thm_RootFieldNumerics_M5_rr_coeff_big
import Theorems.hex_40.hex_f3.Thm_RootFieldNumerics_M5_cnt_two
import Theorems.hex_cd.hex_cb.Thm_RootFieldNumerics_M5_cnt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
theorem _root_.solution (U : ℝ) (hU : 0 < U) (w : ℕ → Polynomial ℝ) (hw : ∀ a, Maj (w a) U (1 / U)) :
    ∀ m n d N : ℕ, m = n + d → Maj ((rr w m N).coeff n) (cnt n d N * U ^ d) (d / U) := by
  intro m
  induction m with
  | zero =>
    intro n d N h
    obtain rfl : n = 0 := by omega
    obtain rfl : d = 0 := by omega
    rcases N with _ | N
    · simpa [rr, cnt] using Maj.zero le_rfl le_rfl
    · simpa [rr, cnt] using Maj.one
  | succ m ih =>
    intro n d N h
    by_cases h1 : N ≤ n
    · rw [rr_coeff_big w _ _ _ h1]
      exact Maj.zero (by positivity) (by positivity)
    by_cases h2 : m + 1 < N
    · rw [rr_small w _ _ h2, coeff_X_pow]
      split_ifs with h3
      · obtain rfl : d = 0 := by omega
        simpa [cnt, show n < N by omega] using Maj.one
      · exact Maj.zero (by positivity) (by positivity)
    obtain ⟨e, rfl⟩ : ∃ e, N = n + e + 1 := ⟨N - n - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hm : m = n + d := by omega
    have he : e ≤ d := by omega
    have hA : (1 / U + (d : ℝ) / U) = ((d + 1 : ℕ) : ℝ) / U := by push_cast; ring
    have t1 := (hw (n + e)).mul (ih n d (n + e + 1) hm) (by positivity) (by positivity)
    have t3 := (hw (n + e)).mul (ih n d (n + e) hm) (by positivity) (by positivity)
    rw [hA] at t1 t3
    have c2 : (cnt n d (n + e + 1) : ℝ) + cnt n d (n + e) = (n + d).choose n * d.choose e := by
      exact_mod_cast cnt_two n d e he
    rw [cnt_top]
    rcases n with _ | n
    · rw [rr_coeff_zero]
      refine (t1.sub t3).mono (by positivity) (le_of_eq ?_) le_rfl
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at c2 ⊢
      rw [← c2]; ring
    · rw [rr_coeff_succ]
      have t2 := ih n (d + 1) (n + 1 + e) (by omega)
      rw [show n + 1 + e = n + e + 1 by omega, cnt_top, show n + e + 1 = n + 1 + e by omega] at t2
      refine ((t1.add t2).sub t3).mono (by positivity) (le_of_eq ?_) le_rfl
      rw [Nat.choose_succ_succ' (n + 1 + d) n, show n + d + 1 = n + 1 + d by omega]
      push_cast at c2 ⊢
      linear_combination (U ^ (d + 1)) * c2
end RootFieldNumerics.M5
