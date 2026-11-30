-- Prove2me | solution 1 for Formalism.CL.CSharpG.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:13:23.187054+00:00
-- url     : https://prove2.me/submissions/12892330-0735-4107-bfab-1d839946eada

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_45.hex_71.Thm_Formalism_CL_CSharpG_one_lt_p
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos
import Theorems.hex_70.hex_2c.Thm_Formalism_CL_CSharpG_km1
import Theorems.hex_7d.hex_a7.Thm_Formalism_CL_CSharpG_alphaN
import Theorems.hex_cf.hex_4b.Thm_Formalism_CL_CSharpG_E_dg
import Theorems.hex_8d.hex_e6.Thm_Formalism_CL_CSharpG_E_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g n r : ℕ) :
    ‖coeff (p ^ (g + 1) * r) (hh p g ^ n) - (if n = r then (p:ℚ_[p])⁻¹ ^ r else 0)‖ ≤
      (p:ℝ) ^ ((r:ℝ) - ((p - 1 : ℕ) : ℝ)) := by
  have hN0 : 0 < p ^ (g + 1) := pow_pos hp.out.pos _
  have hT : TT p g ^ n = C ((p:ℚ_[p])⁻¹ ^ n) * X ^ (p ^ (g + 1) * n) := by
    rw [TT, mul_pow, ← map_pow, ← pow_mul]
  have hsplit : coeff (p ^ (g + 1) * r) (hh p g ^ n) = coeff (p ^ (g + 1) * r) (TT p g ^ n) +
      coeff (p ^ (g + 1) * r) (hh p g ^ n - TT p g ^ n) := by rw [map_sub]; ring
  have hmain : coeff (p ^ (g + 1) * r) (TT p g ^ n) =
      if n = r then (p:ℚ_[p])⁻¹ ^ r else 0 := by
    rw [hT, coeff_C_mul_X_pow]
    by_cases h : n = r
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Nat.eq_of_mul_eq_mul_left hN0 h').symm)]
  rw [hsplit, hmain, add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [pow_zero, pow_zero, sub_self, map_zero, norm_zero]; exact (rp_pos _).le
  by_cases hrn : n ≤ r
  · have hlt : p ^ (g + 1) * n - 1 < p ^ (g + 1) * r := by
      have h1 := Nat.mul_le_mul_left (p ^ (g + 1)) hrn
      have h2 := Nat.mul_pos hN0 hn
      omega
    rw [E_dg g n hn _ hlt, norm_zero]; exact (rp_pos _).le
  · push Not at hrn
    refine (E_bd g n _).trans (Real.rpow_le_rpow_of_exponent_le one_lt_p.le ?_)
    have e : 1 / (p:ℝ) ^ g * ((p ^ (g + 1) * r : ℕ) : ℝ) = p * r := by
      rw [Nat.cast_mul, ← mul_assoc, alphaN]
    rw [e, km1]
    have hr : (r:ℝ) + 1 ≤ n := by exact_mod_cast hrn
    have hP : (1:ℝ) ≤ p := one_lt_p.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hr)]
end Formalism.CL.CSharpG
