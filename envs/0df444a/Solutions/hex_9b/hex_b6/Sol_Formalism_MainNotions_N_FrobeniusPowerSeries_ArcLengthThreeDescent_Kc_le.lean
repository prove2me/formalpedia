-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.Kc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:17.610826+00:00
-- url     : https://prove2.me/submissions/efbaed2e-7189-4225-9183-54eb6977d2e4

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow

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
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ArcLengthThreeDescent
theorem _root_.solution (l b₁ y η : ℕ) [hl : Fact l.Prime] (hy : 1 ≤ y) (hge : l * y ≤ b₁)
    (hlt : b₁ < l * (y + η)) : (ArcLengthThreeDescent.Kc l b₁ y : ℝ) ≤ η + 1 + Real.logb l b₁ := by
  have hl2 : 2 ≤ l := hl.out.two_le
  have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
  have hl0 : 0 < l := by omega
  unfold ArcLengthThreeDescent.Kc
  rw [if_neg (not_lt.2 hge)]
  set a := (b₁ + l - 1) / l with ha
  have ha_le : a ≤ y + η := by
    have h2 : a < y + η + 1 := by
      rw [ha, Nat.div_lt_iff_lt_mul hl0]
      have : (y + η + 1) * l = l * (y + η) + l := by ring
      omega
    omega
  have hly : l ≤ l * y := by nlinarith
  have ha_pos : 1 ≤ a := by
    rw [ha, Nat.le_div_iff_mul_le hl0]
    omega
  have ha_b : a ≤ b₁ := by
    have h3 : a * l ≤ b₁ + l - 1 := Nat.div_mul_le_self _ _
    have h4 : 2 * a ≤ a * l := by nlinarith
    omega
  have hv : padicValNat l (a.choose (y - 1)) ≤ Nat.log l a := by
    rw [← Nat.factorization_def _ hl.out]
    exact Nat.factorization_choose_le_log
  have hlog1 : (Nat.log l a : ℝ) ≤ Real.logb l a := by
    have h1 : ((l ^ Nat.log l a : ℕ) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self l (by omega : a ≠ 0)
    push_cast at h1
    have h2 := Real.logb_le_logb_of_le hl1 (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one hl1, mul_one] at h2
  have hlog2 : Real.logb l a ≤ Real.logb l b₁ :=
    Real.logb_le_logb_of_le hl1 (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha_b)
  have hcast : ((a - (y - 1) + padicValNat l (a.choose (y - 1)) : ℕ) : ℝ) ≤ (η : ℝ) + 1 + (Nat.log l a : ℝ) := by
    have h5 : a - (y - 1) + padicValNat l (a.choose (y - 1)) ≤ η + 1 + Nat.log l a := by omega
    exact_mod_cast h5
  linarith
end ArcLengthThreeDescent
end Formalism.MainNotions.N.FrobeniusPowerSeries
