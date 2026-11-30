-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.num_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:25.381082+00:00
-- url     : https://prove2.me/submissions/3c8fb734-2293-47c7-ad1e-013b8af567ce

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality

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
theorem _root_.solution (C k r N Q cS c0 z Y a : ℝ) (hC : 2 ≤ C) (hk : 1 ≤ k) (hr : 2 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 8 ≤ cS) (hc0 : 0 ≤ c0) (hz : 0 ≤ z) (hY : 2 ≤ Y)
    (hsz : C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + (r * N * c0 + z)) * Y ≤ a) :
    1 ≤ a ∧ N * k * c0 * Y ≤ a := by
  have hk3 : k ≤ k ^ 3 := le_self_pow₀ hk (by norm_num)
  have hr21 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (by linarith)
  have hQ5 : (1 : ℝ) ≤ Q ^ 5 := one_le_pow₀ hQ
  have hk0 : 0 ≤ k := by linarith
  have hN0 : 0 ≤ N := by linarith
  have e1 : k ≤ C * k ^ 3 := le_trans hk3 (le_mul_of_one_le_left (by positivity) (by linarith))
  have e2 : k ≤ C * k ^ 3 * r ^ 2 := le_trans e1 (le_mul_of_one_le_right (by positivity) hr21)
  have e3 : k * N ≤ C * k ^ 3 * r ^ 2 * N := mul_le_mul_of_nonneg_right e2 hN0
  have hP : k * N ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 := le_trans e3 (le_mul_of_one_le_right (by positivity) hQ5)
  have hkN : 1 ≤ k * N := one_le_mul_of_one_le_of_one_le hk hN
  have hrN : 1 ≤ r * N := one_le_mul_of_one_le_of_one_le (by linarith) hN
  have hom : c0 ≤ r * N * c0 + z := by
    have : c0 ≤ r * N * c0 := le_mul_of_one_le_left hc0 hrN
    linarith
  have hS : 0 ≤ cS + (r * N * c0 + z) := by linarith
  have ha0 : k * N * (cS + (r * N * c0 + z)) * Y ≤ a :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hS) (by linarith)) hsz
  constructor
  · have e4 : 1 ≤ k * N * (cS + (r * N * c0 + z)) := one_le_mul_of_one_le_of_one_le hkN (by linarith)
    have e5 : 1 ≤ k * N * (cS + (r * N * c0 + z)) * Y := one_le_mul_of_one_le_of_one_le e4 (by linarith)
    linarith
  · refine le_trans ?_ ha0
    have e6 : k * N * c0 ≤ k * N * (cS + (r * N * c0 + z)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e7 := mul_le_mul_of_nonneg_right e6 (show (0 : ℝ) ≤ Y by linarith)
    calc N * k * c0 * Y = k * N * c0 * Y := by ring
      _ ≤ _ := e7
end Formalism.MainNotions.Pf14
