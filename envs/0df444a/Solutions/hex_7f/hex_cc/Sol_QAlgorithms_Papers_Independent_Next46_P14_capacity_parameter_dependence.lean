-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.capacity_parameter_dependence
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:34:15.501635+00:00
-- url     : https://prove2.me/submissions/5c79ad34-25be-43fe-862d-b2116bc2fd5d

import Theorems.hex_87.hex_42.Thm_QAlgorithms_Papers_Independent_Next46_P14_spir_capacity
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.capacity_parameter_dependence (7fcc63e1-ee9d-46a5-a5f4-57f810f2853e)
Reduction using QAlgorithms.Papers.Independent.Next46.P14.spir_capacity.
The equal-message formula is independent of the message count once K ≥ 2. If the initial capacity is positive, its budget is feasible, and increasing N strictly decreases both 1/(N−1) and 1/N. For fixed positive budget, 1/(N−1) tends to zero. Eventually the capacity is the feasible branch, which tends to one.
-/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter QAlgorithms.Papers.Independent.Next46.P14
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (hequal : ∀ k, m.ell k = 1) (rho : ℝ) (hrho : 0 ≤ rho) :
    (∀ m2 : SpirParameters, m2.p = m.p → m2.N = m.N → 2 ≤ m2.K →
      (∀ k, m2.ell k = 1) → spirCapacity m2 rho = spirCapacity m rho) ∧
    (∀ (N2 : ℕ) (hN2 : 0 < N2), m.N < N2 → 0 < spirCapacity m rho →
      spirCapacity m rho < spirCapacity
        (equalParameters m.p m.prime m.K N2 m.K_pos hN2) rho) ∧
    (0 < rho → Filter.Tendsto
      (fun t : ℕ => spirCapacity
        (equalParameters m.p m.prime m.K (t + 2) m.K_pos (by omega)) rho)
      Filter.atTop (nhds 1)) := by
  have hn : (2 : ℝ) ≤ m.N := by exact_mod_cast hN
  rw [spir_capacity m hK hN hequal rho hrho]
  refine ⟨?_, ?_, ?_⟩
  · intro m2 _ hNs hKs he
    rw [spir_capacity m2 hKs (by omega) he rho hrho, hNs]
  · intro n hp hlt hc
    have hmn : (m.N : ℝ) < n := by exact_mod_cast hlt
    have hf : 1 / ((m.N : ℝ)-1) ≤ rho := by
      by_contra h
      rw [if_neg h, ENNReal.ofReal_zero] at hc
      exact lt_irrefl _ hc
    have hf' := (one_div_lt_one_div_of_lt (by linarith : (0:ℝ) < m.N-1)
      (by linarith : (m.N:ℝ)-1 < (n:ℝ)-1)).le.trans hf
    rw [spir_capacity (equalParameters m.p m.prime m.K n m.K_pos hp) hK (show 2 ≤ n by omega) (fun _ => rfl) rho hrho]
    change ENNReal.ofReal _ < ENNReal.ofReal (if 1 / ((n:ℝ)-1) ≤ rho then 1-1/(n:ℝ) else 0)
    rw [if_pos hf, if_pos hf']
    have h := one_div_lt_one_div_of_lt (by linarith : (0:ℝ) < m.N) hmn
    have hpos : 0 < 1 - 1 / (n:ℝ) :=
      sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  · intro hp
    have ht : Tendsto (fun t : ℕ => ((t+2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hthr : Tendsto (fun t : ℕ => 1 / (((t+2 : ℕ) : ℝ)-1)) atTop (𝓝 0) :=
      by
        have ht1 : Tendsto (fun t : ℕ => ((t+1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        have hsub : ∀ t : ℕ, ((t+2 : ℕ) : ℝ) - 1 = ((t+1 : ℕ) : ℝ) := by
          intro t
          push_cast
          ring
        simp only [hsub, one_div]
        exact tendsto_inv_atTop_zero.comp ht1
    have hl : Tendsto (fun t : ℕ => 1 - 1 / ((t+2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hz : Tendsto (fun t : ℕ => 1 / ((t+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp ht
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
    have he : Tendsto (fun t : ℕ => ENNReal.ofReal (1 - 1 / ((t+2 : ℕ) : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hl
    apply he.congr'
    filter_upwards [hthr.eventually (gt_mem_nhds hp)] with t h
    rw [spir_capacity (equalParameters m.p m.prime m.K (t+2) m.K_pos (by omega)) hK (show 2 ≤ t+2 by omega) (fun _ => rfl) rho hrho]
    exact congrArg ENNReal.ofReal (if_pos h.le).symm

end
