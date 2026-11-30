-- Prove2me | solution 1 for KStar.IdealCounting.log_classNumber_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:12.146124+00:00
-- url     : https://prove2.me/submissions/1ac711ce-2d62-4341-ade5-64a9350350cd

import Definitions.hex_08.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassA
import Definitions.hex_c2.hex_c5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassB
import Definitions.hex_1d.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassC
import Theorems.hex_f3.hex_b7.Thm_KStar_IdealCounting_classNumber_le_card_ideals
import Theorems.hex_30.hex_e1.Thm_KStar_IdealCounting_card_ideals_le_tuples
import Theorems.hex_2c.hex_fa.Thm_KStar_IdealCounting_card_tuples_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open NumberField
namespace KStar.IdealCounting
theorem _root_.solution (K : Type*) [Field K] [NumberField K] :
    Real.log (classNumber K) ≤ Real.log |(discr K : ℝ)| / 2 +
      Module.finrank ℚ K * Real.log (1 + Real.log |(discr K : ℝ)| / 2) := by
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 := classNumber_le_card_ideals K
  have hpos : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  generalize classNumber K = c at h1 hpos ⊢
  have h2 := card_ideals_le_tuples K ⌊√|(discr K : ℝ)|⌋₊
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℚ K = m + 1 :=
    ⟨Module.finrank ℚ K - 1, by have := Module.finrank_pos (R := ℚ) (M := K); omega⟩
  rw [hm] at h2 ⊢
  set s : ℝ := √|(discr K : ℝ)| with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hd
  have hM : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs1)
  have h3 := card_tuples_le m ⌊s⌋₊ hM
  have hMs : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hM' : (1 : ℝ) ≤ ((⌊s⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM
  have hlog : Real.log |(discr K : ℝ)| / 2 = Real.log s := by
    rw [hs, Real.log_sqrt (abs_nonneg _)]
  rw [hlog]
  have hl0 : 0 ≤ Real.log ((⌊s⌋₊ : ℕ) : ℝ) := Real.log_nonneg hM'
  have hl1 : Real.log ((⌊s⌋₊ : ℕ) : ℝ) ≤ Real.log s := Real.log_le_log (by linarith) hMs
  have h4 : (c : ℝ) ≤ s * (1 + Real.log s) ^ (m + 1) := by
    refine le_trans (Nat.cast_le.mpr (h1.trans h2)) (h3.trans ?_)
    have : (1 + Real.log ((⌊s⌋₊ : ℕ) : ℝ)) ^ m ≤ (1 + Real.log s) ^ (m + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) m).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    gcongr
  refine (Real.log_le_log hpos h4).trans (le_of_eq ?_)
  rw [Real.log_mul (by linarith) (pow_ne_zero _ (by linarith)), Real.log_pow]
end KStar.IdealCounting
