-- Prove2me | solution 1 for SYK.CLT.Setting.tsum_higherChaosProjection_le_exp_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:14.68452+00:00
-- url     : https://prove2.me/submissions/9f3d3add-1521-4b56-bef6-ac5f0bfdbc37

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Theorems.hex_62.hex_f0.Thm_SYK_CLT_Setting_sum_higherChaosProjection_le_exp_moment

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    (∑' k : ℕ,
      ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
      ((β ^ 2 * couplingScale (S.params n) ^ 2) ^ 3 / 6) *
        Rademacher.radE (S.N n) (fun ε =>
          |Rademacher.chaos (S.N n) q ε| ^ 3 *
            Real.exp ((β ^ 2 * couplingScale (S.params n) ^ 2) *
              |Rademacher.chaos (S.N n) q ε|)) := by
  apply Real.tsum_le_of_sum_range_le
  · intro k
    positivity
  · intro m
    exact S.sum_higherChaosProjection_le_exp_moment β n m
end Setting
end SYK.CLT
