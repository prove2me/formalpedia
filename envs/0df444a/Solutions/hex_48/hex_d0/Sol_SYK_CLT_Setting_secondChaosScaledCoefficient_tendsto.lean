-- Prove2me | solution 1 for SYK.CLT.Setting.secondChaosScaledCoefficient_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:03.191782+00:00
-- url     : https://prove2.me/submissions/47027431-d54e-4664-886d-789a68673c2f

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_23.hex_7c.Thm_SYK_CLT_secondChaosCoefficient_tendsto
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


section
public section
open Filter Asymptotics
open scoped Topology
namespace SYK.CLT
private theorem Setting.choose_ratio_tendsto {q : ℕ} (S : Setting q) :
    Tendsto (fun n => (Nat.choose (S.N n) q : ℝ) /
      ((S.N n : ℝ) ^ q / (q.factorial : ℝ))) atTop (𝓝 1) := by
  have hequiv := (isEquivalent_choose q).comp_tendsto S.N_tendsto
  have hnonzero : ∀ᶠ n : ℕ in atTop,
      (S.N n : ℝ) ^ q / (q.factorial : ℝ) ≠ 0 := by
    apply Filter.Eventually.of_forall
    intro n
    have hN : (0 : ℝ) < (S.N n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
    exact ne_of_gt (div_pos (pow_pos hN _) (by positivity))
  exact (isEquivalent_iff_tendsto_one hnonzero).1 hequiv
private theorem Setting.inverse_choose_ratio_tendsto {q : ℕ} (S : Setting q) :
    Tendsto (fun n => (S.N n : ℝ) ^ q /
      (2 * (Nat.choose (S.N n) q : ℝ))) atTop
      (𝓝 ((q.factorial : ℝ) / 2)) := by
  have h := (S.choose_ratio_tendsto).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h' : Tendsto (fun n => (q.factorial : ℝ) / 2 *
      ((Nat.choose (S.N n) q : ℝ) /
        ((S.N n : ℝ) ^ q / (q.factorial : ℝ)))⁻¹) atTop
        (𝓝 ((q.factorial : ℝ) / 2)) := by
    simpa using h.const_mul ((q.factorial : ℝ) / 2)
  apply h'.congr'
  apply Filter.Eventually.of_forall
  intro n
  have hN : (0 : ℝ) < (S.N n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have hchoose : (0 : ℝ) < (Nat.choose (S.N n) q : ℝ) := by
    exact_mod_cast Nat.choose_pos (S.q_le_N n)
  dsimp
  field_simp
private theorem Setting.normalized_choose_factor_tendsto {q : ℕ} (S : Setting q) :
    Tendsto (fun n => (S.N n : ℝ) ^ (q / 2) /
      Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) atTop
      (𝓝 (Real.sqrt ((q.factorial : ℝ) / 2))) := by
  have h := (S.inverse_choose_ratio_tendsto).sqrt
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro n
  have hN : (0 : ℝ) < (S.N n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have hpow : (S.N n : ℝ) ^ q = ((S.N n : ℝ) ^ (q / 2)) ^ 2 := by
    obtain ⟨k, hk⟩ := S.q_even
    have hq : q = 2 * k := by omega
    have he : q = (q / 2) * 2 := by omega
    calc
      _ = (S.N n : ℝ) ^ ((q / 2) * 2) := congrArg _ he
      _ = _ := pow_mul _ _ _
  dsimp
  rw [hpow, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  rw [abs_of_nonneg (by positivity)]
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open Filter Asymptotics
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n => S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) atTop
      (𝓝 (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2))) := by
  have hcoeff := secondChaosCoefficient_tendsto hFE β
  have hcount := S.normalized_choose_factor_tendsto
  have hprod := (hcoeff.mul hcount).const_mul (2 : ℝ)
  convert hprod using 1
  · ext n
    have hN : (0 : ℝ) < (S.N n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
    have hq : 1 ≤ q / 2 := by
      have h : 4 ≤ q := S.q_ge_four
      omega
    have hpow : (S.N n : ℝ) ^ (q / 2) =
        (S.N n : ℝ) ^ (q / 2 - 1) * (S.N n : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq]
      rw [pow_succ]
    rw [Setting.fluctuationScale]
    rw [hpow]
    field_simp
  · ring_nf
end Setting
end SYK.CLT
