-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.level_lower_bound_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:49:53.323587+00:00
-- url     : https://prove2.me/submissions/866a8661-eaa3-45c3-a821-64731c517992

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
private lemma mul_mul_add_le_of_abs_le (Cdeg CLa C Ct0 s s' w v N : ℝ) (h1 : |Cdeg| ≤ Ct0) (h3 : |CLa| ≤ C)
    (hs : 0 ≤ s) (hss : s ≤ s') (hw : 0 ≤ w) (hv : 0 ≤ v) (hN : 0 ≤ N) :
    Cdeg * N * (CLa * s * w + v) ≤ Ct0 * N * (C * s' * w + v) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans h3
  have hCt0 : 0 ≤ Ct0 := (abs_nonneg _).trans h1
  have hX : |CLa * s * w + v| ≤ C * s' * w + v := by
    have hm : |CLa| * s ≤ C * s' := mul_le_mul h3 hss hs hC0
    calc |CLa * s * w + v| ≤ |CLa * s * w| + |v| := abs_add_le _ _
      _ = |CLa| * s * w + v := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hw, abs_of_nonneg hv]
      _ ≤ C * s' * w + v := by linarith [mul_le_mul_of_nonneg_right hm hw]
  calc Cdeg * N * (CLa * s * w + v) ≤ |Cdeg * N * (CLa * s * w + v)| := le_abs_self _
    _ = |Cdeg| * N * |CLa * s * w + v| := by rw [abs_mul, abs_mul, abs_of_nonneg hN]
    _ ≤ Ct0 * N * (C * s' * w + v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 hN) hX (abs_nonneg _) (mul_nonneg hCt0 hN)
end Formalism.MainNotions.Pf14
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (Cdeg CLa C Ct0 : ℝ) (h1 : |Cdeg| ≤ Ct0) (h3 : |CLa| ≤ C)
    (p N N₁ Ns L₁ G' k : ℕ) (hNs : Ns ≤ N₁) (hp : 1 ≤ p) (hk : 1 ≤ k) (a : ℝ) (ha : 1 ≤ a) :
    Cdeg * (N : ℝ) * (CLa * (Ns : ℝ) ^ 2 * Real.log a * a / ((p : ℝ) * (k : ℝ)) + a * (p : ℝ) ^ (-(L₁ : ℤ)) +
      (k : ℝ) * (p : ℝ) ^ G') ≤ t0 C Ct0 p N N₁ L₁ G' k a := by
  unfold t0 tableLineDegreeFive.La
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hNs' : (Ns : ℝ) ^ 2 ≤ (N₁ : ℝ) ^ 2 := by
    have : (Ns : ℝ) ≤ N₁ := by exact_mod_cast hNs
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have hw : 0 ≤ Real.log a * a / ((p : ℝ) * (k : ℝ)) := by positivity
  have hv : 0 ≤ a * (p : ℝ) ^ (-(L₁ : ℤ)) + (k : ℝ) * (p : ℝ) ^ G' := by positivity
  have key := mul_mul_add_le_of_abs_le Cdeg CLa C Ct0 ((Ns : ℝ) ^ 2) ((N₁ : ℝ) ^ 2) _ _ (N : ℝ) h1 h3 (by positivity) hNs' hw hv
    (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (key.trans_eq ?_) <;> ring
end Formalism.MainNotions.Pf14
