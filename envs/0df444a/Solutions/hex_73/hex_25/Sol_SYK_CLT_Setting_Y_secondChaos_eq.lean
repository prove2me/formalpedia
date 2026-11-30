-- Prove2me | solution 1 for SYK.CLT.Setting.Y_secondChaos_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:44:37.148742+00:00
-- url     : https://prove2.me/submissions/e9f46ced-1779-449d-8ea5-df020202681d

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Theorems.hex_58.hex_20.Thm_SYK_CLT_Setting_Y_secondChaos_eq_integral_sum
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_77.hex_01.Thm_SYK_CLT_Setting_integral_Y_mul_sq_sub_one_eq
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_3b.hex_2f.Thm_SYK_CLT_Setting_sum_integral_Y_mul_sq_sub_one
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
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.Y_secondChaos_eq_common_of_symmetry_and_sum {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ)
    (hsym : ∀ I J : InteractionIndex (S.N n) q,
      (∫ g : InteractionIndex (S.N n) q → ℝ,
          S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
            ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
        ∫ g : InteractionIndex (S.N n) q → ℝ,
          S.Y β n (WithLp.toLp 2 g) * (g J ^ 2 - 1)
            ∂gaussianCouplings (InteractionIndex (S.N n) q))
    (hsum : (∑ I : InteractionIndex (S.N n) q,
      ∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
        β * deriv (fun b => Real.log (S.meanZ b n)) β) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        (2 * (Nat.choose (S.N n) q : ℝ))) •
        ∑ I : InteractionIndex (S.N n) q, hermiteLp (Pi.single I 2) := by
  classical
  have hcard : (Fintype.card (InteractionIndex (S.N n) q) : ℝ) =
      (Nat.choose (S.N n) q : ℝ) := by simp [InteractionIndex]
  have hcard_ne : (Nat.choose (S.N n) q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (S.q_le_N n)).ne'
  have hcoeff (I : InteractionIndex (S.N n) q) :
      (∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
        β * deriv (fun b => Real.log (S.meanZ b n)) β /
          (Nat.choose (S.N n) q : ℝ) := by
    have hsumI : (∑ J : InteractionIndex (S.N n) q,
        ∫ g : InteractionIndex (S.N n) q → ℝ,
          S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
            ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
        β * deriv (fun b => Real.log (S.meanZ b n)) β := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro J _
      exact (hsym J I).symm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsumI
    apply (eq_div_iff hcard_ne).2
    simpa only [mul_comm (Nat.choose (S.N n) q : ℝ)] using hsumI
  rw [S.Y_secondChaos_eq_integral_sum]
  simp_rw [hcoeff]
  rw [← Finset.smul_sum]
  congr 1
  field_simp
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        (2 * (Nat.choose (S.N n) q : ℝ))) •
        ∑ I : InteractionIndex (S.N n) q, hermiteLp (Pi.single I 2) :=
  S.Y_secondChaos_eq_common_of_symmetry_and_sum β n
    (S.integral_Y_mul_sq_sub_one_eq β n) (S.sum_integral_Y_mul_sq_sub_one β n)
end Setting
end SYK.CLT
