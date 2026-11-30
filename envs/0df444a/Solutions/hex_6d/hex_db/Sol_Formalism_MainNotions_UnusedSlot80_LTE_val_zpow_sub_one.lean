-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.val_zpow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:33:48.276823+00:00
-- url     : https://prove2.me/submissions/a8f9e7a8-21ce-4eb7-8e7d-3a3fda56bfaa

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_fe.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_LTE_v_x_zero
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_sub_one_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem withTop_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) {m : ℤ} (hm : m ≠ 0) :
    v (x ^ m - 1) = v (x - 1) + (padicValInt p m : WithTop ℚ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hm rfl
    have hpv : padicValInt p (n : ℤ) = padicValNat p n := by simp [padicValInt]
    rw [zpow_natCast, hpv]
    exact val_pow_sub_one_nat v hp hp2 hv hy hn
  · have hn : n ≠ 0 := by
      rintro rfl
      exact hm (by simp)
    have hpv : padicValInt p (-(n : ℤ)) = padicValNat p n := by simp [padicValInt]
    have hvx : v x = 0 := v_x_zero v (lt_of_lt_of_le withTop_zero_lt_one hy)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hvx
      simp at hvx
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hx0
    have hvxn : v (x ^ n) = 0 := by
      rw [AddValuation.map_pow, hvx, smul_zero]
    have hinv : v ((x ^ n)⁻¹) = 0 := by
      have h1 : v ((x ^ n)⁻¹) + v (x ^ n) = 0 := by
        rw [← AddValuation.map_mul, inv_mul_cancel₀ hxn, AddValuation.map_one]
      rwa [hvxn, add_zero] at h1
    have hrw : x ^ (-(n : ℤ)) - 1 = -((x ^ n)⁻¹ * (x ^ n - 1)) := by
      rw [zpow_neg, zpow_natCast, mul_sub, inv_mul_cancel₀ hxn, mul_one]
      ring
    rw [hrw, AddValuation.map_neg, AddValuation.map_mul, hinv, zero_add, hpv]
    exact val_pow_sub_one_nat v hp hp2 hv hy hn
end Formalism.MainNotions.UnusedSlot80.LTE
