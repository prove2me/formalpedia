-- Prove2me | solution 1 for Formalism.CL.CSharp.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:39:46.714776+00:00
-- url     : https://prove2.me/submissions/48f22396-8d31-4b1f-a4b0-7bf9a6d09f40

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Theorems.hex_34.hex_46.Thm_Formalism_CL_CSharp_coeff_Zp_pow_lt
import Theorems.hex_7c.hex_d9.Thm_Formalism_CL_CSharp_coeff_Zp_pow_self
import Theorems.hex_7d.hex_f2.Thm_Formalism_CL_CSharp_norm_coeff_Zp_pow_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharp
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharp
theorem _root_.solution (r : ℕ) (s : Finset ℕ) (hr : r ∈ s) (a : ℕ → ℚ_[p]) (ha : ∀ n, ‖a n‖ ≤ 1)
    (v : ℕ) (hv : v < p - 1) (har : ‖a r‖ = (p : ℝ) ^ (-(v : ℤ))) :
    ‖∑ n ∈ s, (Zp p ^ n).coeff (p * r) * a n‖ = (p : ℝ) ^ ((r : ℤ) - v) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  rw [← Finset.add_sum_erase s _ hr]
  have hmain : ‖(Zp p ^ r).coeff (p * r) * a r‖ = (p : ℝ) ^ ((r : ℤ) - v) := by
    rw [coeff_Zp_pow_self, norm_mul, har, norm_pow, norm_inv, Padic.norm_p, inv_inv,
      ← zpow_natCast, ← zpow_add₀ hp0.ne']
    congr 1
  have hrest : ‖∑ n ∈ s.erase r, (Zp p ^ n).coeff (p * r) * a n‖ ≤
      (p : ℝ) ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro n hn
    have hnr : n ≠ r := Finset.ne_of_mem_erase hn
    rw [norm_mul]
    rcases lt_or_gt_of_ne hnr with hlt | hgt
    · rw [coeff_Zp_pow_lt r n hlt, norm_zero, zero_mul]
      positivity
    · calc ‖(Zp p ^ n).coeff (p * r)‖ * ‖a n‖ ≤ ‖(Zp p ^ n).coeff (p * r)‖ * 1 := by
            gcongr; exact ha n
        _ ≤ _ := by rw [mul_one]; exact norm_coeff_Zp_pow_gt r n hgt
  have hlt : (p : ℝ) ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) < (p : ℝ) ^ ((r : ℤ) - v) :=
    zpow_lt_zpow_right₀ hp1 (by omega)
  have hne : ‖(Zp p ^ r).coeff (p * r) * a r‖ ≠
      ‖∑ n ∈ s.erase r, (Zp p ^ n).coeff (p * r) * a n‖ := by
    rw [hmain]; exact (lt_of_le_of_lt hrest hlt).ne'
  rw [Padic.add_eq_max_of_ne hne, hmain]
  exact max_eq_left (hrest.trans hlt.le)
end Formalism.CL.CSharp
