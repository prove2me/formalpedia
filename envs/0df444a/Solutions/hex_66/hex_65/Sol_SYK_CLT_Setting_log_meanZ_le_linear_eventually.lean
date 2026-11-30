-- Prove2me | solution 1 for SYK.CLT.Setting.log_meanZ_le_linear_eventually
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:41.711717+00:00
-- url     : https://prove2.me/submissions/adbc56e2-035b-4190-a21e-9de5890a73a6

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_b7.hex_1d.Thm_SYK_CLT_annealedFreeEnergy_tendsto
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (S.meanZ β n) ≤ C * (S.N n : ℝ) := by
  let C := |hFE.ℓ β| + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlt : hFE.ℓ β < C := by
    dsimp [C]
    linarith [le_abs_self (hFE.ℓ β)]
  have hev := (annealedFreeEnergy_tendsto hFE β).eventually_lt_const hlt
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  have hN : (0 : ℝ) < S.N n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
      (S.q_ge_four.trans (S.q_le_N n))
  change Real.log (S.meanZ β n) / (S.N n : ℝ) < C at hn
  exact ((div_lt_iff₀ hN).mp hn).le
end Setting
end SYK.CLT
