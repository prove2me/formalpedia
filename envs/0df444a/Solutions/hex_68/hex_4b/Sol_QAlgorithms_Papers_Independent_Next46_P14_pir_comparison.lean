-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.pir_comparison
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:34:15.501562+00:00
-- url     : https://prove2.me/submissions/7635e191-39d0-4ee9-acee-796db1efdc35

import Theorems.hex_87.hex_42.Thm_QAlgorithms_Papers_Independent_Next46_P14_spir_capacity
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.pir_comparison (684b1315-5f3d-4ea0-b012-a91d03ae2bed)
Reduction using QAlgorithms.Papers.Independent.Next46.P14.spir_capacity.
Set x = 1/N. At a feasible randomness budget the SPIR rate is 1−x. For every positive K, multiplying the finite geometric sum by 1−x gives 1−x^K < 1, so its reciprocal is strictly larger. The sums converge to the nonzero limit (1−x)⁻¹. Invert and use continuity of the embedding into the extended nonnegative reals.
-/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter QAlgorithms.Papers.Independent.Next46.P14
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (hequal : ∀ k, m.ell k = 1) (rho : ℝ)
    (hrho : 1 / ((m.N : ℝ) - 1) ≤ rho) :
    spirCapacity m rho < ENNReal.ofReal (pirExpression m.K m.N) ∧
    Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (pirExpression (k + 2) m.N))
      Filter.atTop (nhds (spirCapacity m rho)) := by
  let x := 1 / (m.N : ℝ)
  have hn : (2 : ℝ) ≤ m.N := by exact_mod_cast hN
  have hx : 0 < x := one_div_pos.mpr (by linarith)
  have h1 : x < 1 := (div_lt_iff₀ (by linarith : 0 < (m.N : ℝ))).mpr (by linarith)
  have hpos : 0 < 1 - x := by linarith
  rw [spir_capacity m hK hN hequal rho ((one_div_pos.mpr (by linarith : 0 < (m.N : ℝ) - 1)).le.trans hrho),
      if_pos hrho]
  constructor
  · let S := ∑ i ∈ Finset.range m.K, x ^ i
    have hs : 0 < S := Finset.sum_pos (fun i _ => pow_pos hx i)
      ⟨0, Finset.mem_range.mpr m.K_pos⟩
    have hmul : S * (x - 1) = x ^ m.K - 1 := geom_sum_mul x m.K
    apply ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hs) |>.mpr
    change 1 - x < S⁻¹
    rw [← one_div, lt_div_iff₀ hs]
    nlinarith [pow_pos hx m.K]
  · have hsum := (hasSum_geometric_of_lt_one hx.le h1).tendsto_sum_nat
    have hlim := (hsum.comp (tendsto_add_atTop_nat 2)).inv₀ (inv_ne_zero hpos.ne')
    rw [inv_inv] at hlim
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim

end
