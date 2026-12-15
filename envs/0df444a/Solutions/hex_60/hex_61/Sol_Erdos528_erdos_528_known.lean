-- Prove2me | solution 1 for Erdos528.erdos_528_known
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:35:59.939766+00:00
-- url     : https://prove2.me/submissions/9da1bc9e-56ab-4132-af86-aaded8b4da27

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic
import Theorems.hex_60.hex_89.Thm_Erdos528_connectiveConstant_le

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

/-- **Hammersley–Morton.** The limit `C_k = lim_{n → ∞} f(n, k)^{1/n}` exists. -/
theorem tendsto_connectiveConstant (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) := by
  rw [connectiveConstant_eq hk]
  exact tendsto_exp_lim hk

/-- The trivial lower bound `k ≤ C_k`. -/
theorem le_connectiveConstant (hk : 1 ≤ k) : (k : ℝ) ≤ connectiveConstant k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [connectiveConstant_eq hk, ← Real.exp_log hk', Real.exp_le_exp]
  refine ge_of_tendsto ((u_subadditive hk).tendsto_lim (bddBelow_u hk)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', u, mul_comm, ← Real.log_pow]
  apply Real.log_le_log (pow_pos hk' n)
  exact_mod_cast pow_le_f n k

section Bridges

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) ∧
      (k : ℝ) ≤ connectiveConstant k ∧ connectiveConstant k ≤ 2 * k - 1 :=
  ⟨tendsto_connectiveConstant hk, le_connectiveConstant hk, connectiveConstant_le hk⟩
