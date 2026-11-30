-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValNat_window_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:58.592272+00:00
-- url     : https://prove2.me/submissions/1966d640-8438-41d4-af8e-adb30b0552a5

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Theorems.hex_75.hex_96.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_add_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
private theorem floor_div_add_sub_floor_div_le_div_add_one (q m S : ℕ) (hq : 0 < q) :
    (((m + S) / q : ℕ) : ℝ) - ((m / q : ℕ) : ℝ) ≤ (S : ℝ) / (q : ℝ) + 1 := by
  have h1 : (m + S) / q * q ≤ m + S := Nat.div_mul_le_self _ _
  have h2 : m < q * (m / q) + q := by
    have h3 := Nat.div_add_mod m q
    have h4 := Nat.mod_lt m hq
    omega
  have h1' : (((m + S) / q : ℕ) : ℝ) * q ≤ (m : ℝ) + S := by exact_mod_cast h1
  have h2' : (m : ℝ) < q * ((m / q : ℕ) : ℝ) + q := by exact_mod_cast h2
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h5 : ((((m + S) / q : ℕ) : ℝ) - ((m / q : ℕ) : ℝ) - 1) * q ≤ S := by
    nlinarith
  have h6 : (((m + S) / q : ℕ) : ℝ) - ((m / q : ℕ) : ℝ) - 1 ≤ S / q := by
    rw [le_div_iff₀ hq']; exact h5
  linarith
private theorem sum_padicValNat_window_le_of_log_lt (l : ℕ) [hp : Fact l.Prime] (m S b : ℕ)
    (hb : Nat.log l (m + S) < b) :
    ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + ((b - 1 : ℕ) : ℝ) := by
  have hl : 2 ≤ l := hp.out.two_le
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hA := padicValNat_factorial (p := l) (n := m + S) hb
  have hB := padicValNat_factorial (p := l) (n := m)
    (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)
  have h1 := padicValNat_factorial_add_sum l m S
  rw [hA, hB] at h1
  have h1' : ∑ i ∈ Finset.Ico 1 b, ((m / l ^ i : ℕ) : ℝ) +
      ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) =
      ∑ i ∈ Finset.Ico 1 b, (((m + S) / l ^ i : ℕ) : ℝ) := by
    exact_mod_cast h1
  have key : ∀ i ∈ Finset.Ico 1 b, (((m + S) / l ^ i : ℕ) : ℝ) - ((m / l ^ i : ℕ) : ℝ) ≤
      (S : ℝ) * ((l : ℝ)⁻¹) ^ i + 1 := by
    intro i _
    have hq : 0 < l ^ i := pow_pos (by omega) i
    have := floor_div_add_sub_floor_div_le_div_add_one (l ^ i) m S hq
    rw [Nat.cast_pow] at this
    rw [inv_pow, ← div_eq_mul_inv]
    exact this
  have hsum : ∑ i ∈ Finset.Ico 1 b, (((m + S) / l ^ i : ℕ) : ℝ) -
      ∑ i ∈ Finset.Ico 1 b, ((m / l ^ i : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 b, ((S : ℝ) * ((l : ℝ)⁻¹) ^ i + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum key
  have hl0 : (l : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hl1 : (l : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hgeom : ∑ i ∈ Finset.Ico 1 b, ((l : ℝ)⁻¹) ^ i ≤ 1 / ((l : ℝ) - 1) := by
    have hx0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
    have hx1 : (l : ℝ)⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one (by linarith)]; linarith
    refine (geom_sum_Ico_le_of_lt_one hx0 hx1).trans (le_of_eq ?_)
    rw [pow_one]
    field_simp
  have hcard : ∑ i ∈ Finset.Ico 1 b, ((S : ℝ) * ((l : ℝ)⁻¹) ^ i + 1) =
      S * ∑ i ∈ Finset.Ico 1 b, ((l : ℝ)⁻¹) ^ i + ((b - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
  have hS : (S : ℝ) * ∑ i ∈ Finset.Ico 1 b, ((l : ℝ)⁻¹) ^ i ≤ S / ((l : ℝ) - 1) := by
    calc (S : ℝ) * ∑ i ∈ Finset.Ico 1 b, ((l : ℝ)⁻¹) ^ i ≤ S * (1 / ((l : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = S / ((l : ℝ) - 1) := by rw [mul_one_div]
  linarith
private theorem natLog_le_logb_natCast_of_two_le (l n : ℕ) (hl : 2 ≤ l) :
    ((Nat.log l n : ℕ) : ℝ) ≤ Real.logb l (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hl1 : (1 : ℝ) < l := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [Real.le_logb_iff_rpow_le hl1 (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self l hn.ne'
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (m S : ℕ) :
    ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + Real.logb l ((m + S : ℕ) : ℝ) := by
  have hl : 2 ≤ l := hp.out.two_le
  have h := sum_padicValNat_window_le_of_log_lt l m S (Nat.log l (m + S) + 1) (Nat.lt_succ_self _)
  have h2 := natLog_le_logb_natCast_of_two_le l (m + S) hl
  simp only [Nat.add_sub_cancel] at h
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
