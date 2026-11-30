-- Prove2me | solution 1 for SYK.CLT.Setting.higherChaosProjection_isLittleO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:33.225553+00:00
-- url     : https://prove2.me/submissions/0187474a-789d-48e4-ba05-ae0925423db7

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Theorems.hex_fc.hex_d2.Thm_SYK_CLT_Setting_tsum_higherChaosProjection_le_power
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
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
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem rate_little_o {q : ℕ} (S : Setting q) (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) (C : ℝ)
    (hbound : ∀ n, F n ≤ C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1))) :
    F =o[atTop] (fun n => (S.N n : ℝ) ^ (2 - (q : ℝ))) := by
  have hq : 0 < (q : ℝ) / 2 - 1 := by
    have h : (4 : ℝ) ≤ q := by exact_mod_cast S.q_ge_four
    linarith
  have hN : Tendsto (fun n => (S.N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.N_tendsto
  have hpower : Tendsto (fun n => (S.N n : ℝ) ^ (-((q : ℝ) / 2 - 1)))
      atTop (𝓝 0) := (tendsto_rpow_neg_atTop hq).comp hN
  have hx (n : ℕ) : (0 : ℝ) < (S.N n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have hratio (n : ℕ) :
      (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) /
          (S.N n : ℝ) ^ (2 - (q : ℝ)) =
        (S.N n : ℝ) ^ (-((q : ℝ) / 2 - 1)) := by
    rw [← Real.rpow_sub (hx n)]
    congr 1
    ring
  apply (isLittleO_iff_tendsto (f := F)
    (g := fun n => (S.N n : ℝ) ^ (2 - (q : ℝ))) (by
      intro n hn
      exact False.elim ((Real.rpow_pos_of_pos (hx n) _).ne' hn))).2
  have hupper : Tendsto (fun n => C * (S.N n : ℝ) ^ (-((q : ℝ) / 2 - 1)))
      atTop (𝓝 0) := by simpa using hpower.const_mul C
  apply squeeze_zero (fun n => div_nonneg (hF n) (Real.rpow_nonneg (hx n).le _))
    (fun n => ?_) hupper
  calc
    F n / (S.N n : ℝ) ^ (2 - (q : ℝ)) ≤
        (C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1))) /
          (S.N n : ℝ) ^ (2 - (q : ℝ)) :=
      div_le_div_of_nonneg_right (hbound n) (Real.rpow_nonneg (hx n).le _)
    _ = C * (S.N n : ℝ) ^ (-((q : ℝ) / 2 - 1)) := by
      rw [mul_div_assoc, hratio]
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      (fun n => ∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) =o[atTop]
        (fun n => (S.N n : ℝ) ^ (2 - (q : ℝ))) := by
  obtain ⟨βq, hβq, C, hbound⟩ := S.tsum_higherChaosProjection_le_power
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  apply rate_little_o S _ (fun n => ?_) C (hbound β hβ)
  exact tsum_nonneg (fun k => by positivity)
end Setting
end SYK.CLT
