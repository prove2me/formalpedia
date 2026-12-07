-- Prove2me | solution 1 for CityLMW25.no_srf
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:01:44.517789+00:00
-- url     : https://prove2.me/submissions/c79d9cb9-c08c-4dc0-b18c-0bb83cc52d0c

import Mathlib
import Definitions.hex_cd.hex_fe.Def_CityLMW25
import Theorems.hex_ff.hex_02.Thm_CityLMW25_split_of_srf
import Theorems.hex_44.hex_ad.Thm_CityLMW25_no_split

namespace CityLMW25

lemma SplitScheme.Correct.mono {N M ℓ : ℕ} {S : SplitScheme N M ℓ} {ε ε' : ℝ}
    (h : S.Correct ε) (hε : ε ≤ ε') : S.Correct ε' :=
  fun db i => le_trans (by linarith) (h db i)

theorem no_srf' {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ Bq : ℕ} (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (srfOracle D) (1 / 20)) (hs : S.Secure (srfOracle D) Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tK : ℝ) + 40 * N * (tQ : ℝ) ^ 2 * tP) * Real.logb 2 (2 * Fintype.card D + 1)) := by
  obtain ⟨T, hTc, hTs, hTk⟩ := split_of_srf S hq (40 * tQ * tP)
  have hc' : T.Correct (1 / 10) := by
    refine (hTc _ hc).mono ?_
    have h1 : (2 * (tQ : ℝ) * tP) / ((40 * tQ * tP : ℕ) + 1) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) tQ) (Nat.cast_nonneg (α := ℝ) tP)]
    linarith
  have key := no_split T hN hℓ hc' (hTs _ _ hs)
  refine le_trans key ?_
  have hD : (1 : ℝ) ≤ 2 * Fintype.card D + 1 := by linarith [(Nat.cast_nonneg (Fintype.card D) : (0:ℝ) ≤ _)]
  have hlogD : 0 ≤ Real.logb 2 (2 * Fintype.card D + 1) := Real.logb_nonneg (by norm_num) hD
  rcases Nat.eq_zero_or_pos (Fintype.card T.Kq) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero, mul_zero]
    rcases Nat.eq_zero_or_pos (Fintype.card S.K) with hK | hK
    · rw [hK]; simp only [Nat.cast_zero, Real.logb_zero, zero_add]; positivity
    · have : 0 ≤ Real.logb 2 (Fintype.card S.K) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hK)
      positivity
  · have hK : 0 < Fintype.card S.K := by
      rcases Nat.eq_zero_or_pos (Fintype.card S.K) with hK | hK
      · rw [hK, zero_mul] at hTk; omega
      · exact hK
    have hle : (Fintype.card T.Kq : ℝ) ≤ Fintype.card S.K * (2 * Fintype.card D + 1) ^ (tK + N * (40 * tQ * tP) * tQ) := by
      exact_mod_cast hTk
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hpos) hle
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at this
    have e : ((tK + N * (40 * tQ * tP) * tQ : ℕ) : ℝ) = (tK : ℝ) + 40 * N * (tQ : ℝ) ^ 2 * tP := by
      push_cast; ring
    rw [e] at this
    linarith


end CityLMW25

open CityLMW25 in
theorem solution {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ Bq : ℕ} (hq : S.QBounds tK tP tQ)
    (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (srfOracle D) (1 / 20)) (hs : S.Secure (srfOracle D) Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * (Real.logb 2 (Fintype.card S.K) +
      ((tK : ℝ) + 40 * N * (tQ : ℝ) ^ 2 * tP) * Real.logb 2 (2 * Fintype.card D + 1)) := by
  apply CityLMW25.no_srf' <;> assumption
