-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_s1_bound_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:28:12.512344+00:00
-- url     : https://prove2.me/submissions/13457655-e76d-46a7-9bc1-e9d0ca1674ed

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal
import Theorems.hex_8f.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_realA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l b w S η b₀ b₁ w' : ℕ) (hl : 11 ≤ l) (Sg : ℝ)
    (hSg : Sg = ((b + η + S : ℕ) : ℝ) / (l : ℝ) ^ 2 + ((w : ℝ) + S + η) / l +
      Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) + 1)
    (hsm : 40 * Sg ≤ (b : ℝ) / 4) (h20w : 20 * w ≤ b) (h20η : 20 * η ≤ b) (hw'1 : 1 ≤ w')
    (hw'w : w' ≤ w) (hbb₁ : b ≤ b₁) (hb₀ : b₀ ≤ b + η) :
    ∃ s₁ : ℕ, 1 ≤ s₁ ∧ (s₁ : ℝ) ≤ max 1 ((w' : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg) + 1 ∧
      (b₀ + l - 1) / l + s₁ ≤ b₁ + S ∧
      ¬ ((s₁ : ℝ) ≤ max 0 ((w' : ℝ) - ((b₁ + S - ((b₀ + l - 1) / l + s₁ - 1) : ℕ) : ℝ) / l + 2 +
        Real.logb l w')) := by
  have hL : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hL0 : (0 : ℝ) < l := by linarith
  have hL1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hl1 : (1 : ℝ) < l := by linarith
  have hw'1r : (1 : ℝ) ≤ w' := by exact_mod_cast hw'1
  have hw'wr : (w' : ℝ) ≤ w := by exact_mod_cast hw'w
  have h20wr : 20 * (w : ℝ) ≤ b := by exact_mod_cast h20w
  have h20ηr : 20 * (η : ℝ) ≤ b := by exact_mod_cast h20η
  have hbb₁r : (b : ℝ) ≤ b₁ := by exact_mod_cast hbb₁
  have hb₀r : (b₀ : ℝ) ≤ b + η := by exact_mod_cast hb₀
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg η
  have hb20 : (20 : ℝ) ≤ b := by linarith
  have hN : ((b + η + S : ℕ) : ℝ) = b + η + S := by push_cast; ring
  obtain ⟨c, hc⟩ : ∃ c, c = (b₀ + l - 1) / l := ⟨_, rfl⟩
  rw [← hc]
  have hcl' : c * l + 1 ≤ b₀ + l := by
    have h := Nat.div_mul_le_self (b₀ + l - 1) l
    rw [← hc] at h
    omega
  have hclr : (c : ℝ) * l + 1 ≤ b₀ + l := by exact_mod_cast hcl'
  obtain ⟨lg, hlg⟩ : ∃ lg, lg = Real.logb l w' := ⟨_, rfl⟩
  rw [← hlg]
  have hlg0 : 0 ≤ lg := hlg ▸ Real.logb_nonneg hl1 hw'1r

  have hlog40 : 1 < Real.log 40 := by
    have h3 : 1 - (3 : ℝ)⁻¹ ≤ Real.log 3 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h27 : Real.log ((3 : ℝ) ^ 3) ≤ Real.log 40 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h27
    push_cast at h27
    linarith
  have hlogl : 0 < Real.log l := Real.log_pos hl1
  have hloglt : Real.log l < l := by
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  have hslack : lg + 1 / l ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := by
    rw [hN, hlg]
    have h40 : 40 * (w' : ℝ) ≤ 2 * ((b : ℝ) + η + S) := by linarith
    have hmono : Real.logb l (40 * w') ≤ Real.logb l (2 * ((b : ℝ) + η + S)) :=
      Real.logb_le_logb_of_le hl1 (by positivity) h40
    rw [Real.logb_mul (by norm_num) (by positivity)] at hmono
    have h1 : 1 / (l : ℝ) ≤ Real.logb l 40 := by
      rw [Real.logb, div_le_div_iff₀ hL0 hlogl]
      nlinarith [mul_pos (sub_pos.mpr hlog40) hL0]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (w' : ℝ) - ((b₁ : ℝ) + S - c + 1) / l + 2 + lg := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = ⌊max 0 (Q * l / (l - 1))⌋₊ + 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s₁ := by rw [hs₁]; exact Nat.le_add_left 1 _
  have hsgt : Q * l / (l - 1) < s₁ := by
    have := Nat.lt_floor_add_one (max 0 (Q * l / (l - 1)))
    rw [hs₁]
    push_cast
    exact lt_of_le_of_lt (le_max_right _ _) this
  have hsle : (s₁ : ℝ) ≤ max 0 (Q * l / (l - 1)) + 1 := by
    rw [hs₁]
    push_cast
    linarith [Nat.floor_le (le_max_left 0 (Q * l / (l - 1)))]
  have hA := realA (l : ℝ) w' (((b₁ : ℝ) + S) / l) ((c : ℝ) / l) lg (((w : ℝ) + S + η) / l) hL
    (by linarith) (by positivity) (by positivity) hlg0
    (div_le_div_of_nonneg_right (by linarith) hL0.le)
  have hQle : Q ≤ (w' : ℝ) - ((b₁ : ℝ) + S) / l + (c : ℝ) / l + 2 + lg := by
    have e : ((b₁ : ℝ) + S - c + 1) / l = ((b₁ : ℝ) + S) / l - c / l + 1 / l := by ring
    have : 0 < 1 / (l : ℝ) := by positivity
    rw [hQ, e]
    linarith
  have hfrac : 0 < (l : ℝ) / (l - 1) := div_pos hL0 hL1
  have hX : max 0 (Q * l / (l - 1)) ≤
      ((l : ℝ) / (l - 1)) * max 0 ((w' : ℝ) - ((b₁ : ℝ) + S) / l + (c : ℝ) / l + 2 + lg) := by
    apply max_le (mul_nonneg hfrac.le (le_max_left _ _))
    have e : Q * l / (l - 1) = ((l : ℝ) / (l - 1)) * Q := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_trans hQle (le_max_right _ _)) hfrac.le
  have hc1 : (c : ℝ) * l ≤ ((b : ℝ) + η + S) + l := by linarith
  have hcL : (c : ℝ) / l ≤ ((b + η + S : ℕ) : ℝ) / (l : ℝ) ^ 2 + 1 / l := by
    rw [hN, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hL0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc1 (sq_nonneg (l : ℝ))]
  have hR : (w' : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * ((c : ℝ) / l + ((w : ℝ) + S + η) / l + lg + 1) ≤
      (w' : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg := by
    rw [hSg]
    linarith
  have hupper : (s₁ : ℝ) ≤ max 1 ((w' : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg) + 1 := by
    have h2 := max_le_max (show (0 : ℝ) ≤ 1 by norm_num) hR
    linarith [le_trans hX hA]
  have hSgb : Sg ≤ (b : ℝ) / 160 := by linarith
  have hBq : 0 ≤ ((b₁ : ℝ) + S) / l := by positivity
  have hupper' : (s₁ : ℝ) ≤ 2 + (b : ℝ) / 20 + (b : ℝ) / 50 := by
    have : max 1 ((w' : ℝ) - ((b₁ : ℝ) + S) / l + 16 / 5 * Sg) ≤ 1 + (b : ℝ) / 20 + (b : ℝ) / 50 :=
      max_le (by linarith) (by linarith)
    linarith
  have hcb : (c : ℝ) ≤ ((b : ℝ) + η) / 11 + 1 := by
    have h' : ((c : ℝ) - 1) * l ≤ (b : ℝ) + η := by linarith
    rcases le_or_gt (c : ℝ) 1 with h | h
    · have : 0 ≤ ((b : ℝ) + η) / 11 := by positivity
      linarith
    · have : ((c : ℝ) - 1) * 11 ≤ ((c : ℝ) - 1) * l := mul_le_mul_of_nonneg_left hL (by linarith)
      linarith
  have hsum : (c : ℝ) + s₁ ≤ b₁ + S := by linarith
  have hnat : c + s₁ ≤ b₁ + S := by exact_mod_cast hsum
  refine ⟨s₁, hs1, hupper, hnat, ?_⟩
  intro hle
  have hcast : ((b₁ + S - (c + s₁ - 1) : ℕ) : ℝ) = (b₁ : ℝ) + S - c - s₁ + 1 := by
    rw [Nat.cast_sub (le_trans (Nat.sub_le _ _) hnat), Nat.cast_sub (le_add_left hs1)]
    push_cast
    ring
  rw [hcast] at hle
  have hpos : (0 : ℝ) < s₁ := by exact_mod_cast hs1
  rcases le_max_iff.mp hle with h | h
  · linarith
  · have e : (w' : ℝ) - ((b₁ : ℝ) + S - c - s₁ + 1) / l + 2 + lg = Q + s₁ / l := by
      rw [hQ]
      ring
    rw [e] at h
    have h' := mul_le_mul_of_nonneg_right h hL0.le
    have e2 : (s₁ : ℝ) / l * l = s₁ := by field_simp
    rw [add_mul, e2] at h'
    have h3 : (s₁ : ℝ) ≤ Q * l / (l - 1) := by
      rw [le_div_iff₀ hL1]
      linarith
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
