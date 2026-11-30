-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_T_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:33:39.132137+00:00
-- url     : https://prove2.me/submissions/a19a6c19-fe3d-435a-ab77-b00644667917

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Theorems.hex_39.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_p_ne
import Theorems.hex_43.hex_4b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_zpow_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
variable (R p)
variable {R p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) {x : K} (hx : x ≠ 0) : BddAbove (rationalLowerBounds R p x) := by
  have hp0 := nm_p_ne h
  obtain ⟨n, hn⟩ := (h.rk x hx).1
  refine ⟨n, ?_⟩
  rintro q ⟨a, b, hb, rfl, hP⟩
  have hxb : x ^ b ≠ 0 := pow_ne_zero _ hx
  have e : (p : K) ^ ((n : ℤ) * b - a) = ((p : K) ^ n / x) ^ b * (x ^ b * (p : K) ^ (-a)) := by
    rw [sub_eq_add_neg, zpow_add₀ hp0, ← Nat.cast_mul, zpow_natCast, div_pow, ← pow_mul, div_eq_mul_inv,
      mul_assoc, inv_mul_cancel_left₀ hxb]
  have hmem : (p : K) ^ ((n : ℤ) * b - a) ∈ R := e ▸ R.mul_mem (R.pow_mem hn b) hP
  have h0 := (nm_zpow_mem_iff h _).1 hmem
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have : (a : ℤ) ≤ (n : ℤ) * b := by linarith
  exact_mod_cast this
end Formalism.MainNotions.FormalGroupSystem.Pf
