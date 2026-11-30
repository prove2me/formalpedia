-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:11:19.528266+00:00
-- url     : https://prove2.me/submissions/03b0bcef-73e8-4db5-8914-98ea35c1fecc

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_e4.hex_cc.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_sub_one_coprime
import Theorems.hex_9b.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_pk_sub_one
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
private theorem withTop_rat_natCast_nonneg (k : ℕ) : (0 : WithTop ℚ) ≤ (k : WithTop ℚ) := by
  exact_mod_cast (Nat.cast_nonneg k : (0 : ℚ) ≤ k)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) {m : ℕ} (hm : m ≠ 0) :
    v (x ^ m - 1) = v (x - 1) + (padicValNat p m : WithTop ℚ) := by
  haveI := Fact.mk hp
  obtain ⟨n, hn⟩ := (pow_padicValNat_dvd : p ^ padicValNat p m ∣ m)
  have hpn : ¬ p ∣ n := by
    rintro ⟨c, rfl⟩
    exact pow_succ_padicValNat_not_dvd hm ⟨c, hn.trans (by ring)⟩
  have key : x ^ m = (x ^ (p ^ padicValNat p m)) ^ n := by
    rw [← pow_mul, ← hn]
  have hz := val_pow_pk_sub_one v hp hp2 hv hy (padicValNat p m)
  have hzpos : 0 < v (x ^ (p ^ padicValNat p m) - 1) := by
    rw [hz]
    exact lt_of_lt_of_le withTop_zero_lt_one
      (le_trans hy (le_add_of_nonneg_right (withTop_rat_natCast_nonneg _)))
  rw [key, val_pow_sub_one_coprime v hp hv hzpos hpn, hz]
end Formalism.MainNotions.UnusedSlot80.LTE
