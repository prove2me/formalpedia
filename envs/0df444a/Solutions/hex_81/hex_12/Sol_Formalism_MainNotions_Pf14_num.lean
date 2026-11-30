-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:16.210863+00:00
-- url     : https://prove2.me/submissions/6c1b44e2-a3a2-433f-a981-c2a6c41e516d

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Theorems.hex_7c.hex_3d.Thm_Formalism_MainNotions_Pf14_num_size
import Theorems.hex_2a.hex_52.Thm_Formalism_MainNotions_Pf14_level_bound_numeric
import Theorems.hex_7a.hex_30.Thm_Formalism_MainNotions_Pf14_num_count
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution : Num := by
  intro C Ct0 CD1 Cr h0 h1 h2 hC2 hC3 hC4 hC5 p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hH
  obtain ⟨hp, hr, _, hN1, _, hY, _, hk, _, hD, hc, hsz⟩ := hH
  have hN1pos : 1 ≤ orbitWindowCount r de h x := by unfold orbitWindowCount; omega
  have hNnat : 1 ≤ TT.card := by
    rcases Nat.eq_zero_or_pos TT.card with h0' | h0'
    · rw [h0', Nat.mul_zero] at hN1
      have : 0 < orbitWindowCount r de h x ^ 2 := by positivity
      omega
    · exact h0'
  have hN : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hNnat
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : 1 ≤ m + 1 := by omega
    exact_mod_cast this
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : (1 : ℝ) < p := by
    have : 1 < p := by omega
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ : (1 : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := one_le_pow₀ hp1.le
  have hY2 : (2 : ℝ) ≤ Y := le_trans hr2 hY
  have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ 2 * (r : ℝ) * n' * cpp := by positivity
  have hcS : (8 : ℝ) ≤ cStar := by
    have : 8 ≤ cStar := by omega
    exact_mod_cast this
  obtain ⟨ha1, ha2⟩ := num_size C _ _ _ _ _ _ _ Y a hC2 hk1 hr2 hN hQ hcS hc0 hz hY2 hsz
  have hapos : 0 < a := by linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlogb : 0 ≤ Real.logb p a := Real.logb_nonneg hp1 ha1
  refine ⟨?_, mul_nonneg (by linarith) hc0, ?_, ?_⟩
  · unfold t0 om tableLineDegreeFive.tBound
    have hLa : 0 ≤ tableLineDegreeFive.La C (orbitWindowCount r de h x) a := by
      unfold tableLineDegreeFive.La
      have : 0 ≤ C := by linarith
      positivity
    have hX0 : 0 ≤ tableLineDegreeFive.La C (orbitWindowCount r de h x) a * a / ((p : ℝ) * ((m + 1 : ℕ) : ℝ)) + a * (p : ℝ) ^ (-(L₁ : ℤ)) +
        ((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ goodG' r de h x := by
      have e1 : 0 ≤ tableLineDegreeFive.La C (orbitWindowCount r de h x) a * a / ((p : ℝ) * ((m + 1 : ℕ) : ℝ)) := by positivity
      have e2 : 0 ≤ a * (p : ℝ) ^ (-(L₁ : ℤ)) := by positivity
      have e3 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) ^ goodG' r de h x := by positivity
      linarith
    have key := level_bound_numeric C Ct0 r TT.card _ c0 (2 * (r : ℝ) * n' * cpp) hC2 hC3 hr2 (by linarith) hX0 hc0
    refine le_trans key (le_of_eq ?_)
    ring
  · refine le_trans ?_ hD
    have e1 : CD1 * (TT.card : ℝ) ≤ C * (TT.card : ℝ) := mul_le_mul_of_nonneg_right hC4 (by linarith)
    have e2 : CD1 * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ C * (TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right e1 (by positivity)
    exact mul_le_mul_of_nonneg_right e2 hlogb
  · exact num_count C Cr r _ Y a c0 TT.card h2 hC5 hr2 hk1 hN hY2 hc0 ha1 ha2
end Formalism.MainNotions.Pf14
