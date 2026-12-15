-- Prove2me | solution 1 for Erdos528.connectiveConstant_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:34:41.686072+00:00
-- url     : https://prove2.me/submissions/2565f9c5-415b-47db-9516-5e465e4d8d2b

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic
import Theorems.hex_06.hex_72.Thm_Erdos528_f_le_two_mul

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

lemma u_nonneg (hk : 1 ≤ k) (n : ℕ) : 0 ≤ u k n :=
  Real.log_nonneg (by exact_mod_cast one_le_f n hk)

lemma bddBelow_u (hk : 1 ≤ k) : BddBelow (Set.range fun n : ℕ => u k n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (u_nonneg hk n) n.cast_nonneg⟩

lemma root_eq_exp (hk : 1 ≤ k) (n : ℕ) :
    (f n k : ℝ) ^ (1 / (n : ℝ)) = Real.exp (u k n / n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast one_le_f n hk), u, mul_one_div]

lemma tendsto_exp_lim (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (u_subadditive hk).lim)) := by
  simp_rw [root_eq_exp hk]
  exact (Real.continuous_exp.tendsto _).comp ((u_subadditive hk).tendsto_lim (bddBelow_u hk))

lemma connectiveConstant_eq (hk : 1 ≤ k) :
    connectiveConstant k = Real.exp (u_subadditive hk).lim :=
  (tendsto_exp_lim hk).limUnder_eq

section Bridges

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (hk : 1 ≤ k) : connectiveConstant k ≤ 2 * k - 1 := by
  have hb : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k - 1)
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hcast, connectiveConstant_eq hk, ← Real.exp_log hb, Real.exp_le_exp]
  have hlim : Tendsto (fun n : ℕ => Real.log ((2 * k - 1 : ℕ) : ℝ) + Real.log 2 / n) atTop
      (𝓝 (Real.log ((2 * k - 1 : ℕ) : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto ((u_subadditive hk).tendsto_lim (bddBelow_u hk)) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', u, mul_comm, ← Real.log_pow,
    ← Real.log_mul (pow_pos hb n).ne' (by norm_num)]
  apply Real.log_le_log (by exact_mod_cast one_le_f n hk)
  have := f_le_two_mul n hk
  calc (f n k : ℝ) ≤ ((2 * (2 * k - 1) ^ n : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring
