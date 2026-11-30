-- Prove2me | solution 1 for SYK.CLT.Setting.Y_zeroChaos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:52.782936+00:00
-- url     : https://prove2.me/submissions/a1e90800-d9fe-42b4-975d-9c9cca7f073c

module
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Theorems.hex_9e.hex_39.Thm_SYK_CLT_integral_Y_pi
public import Theorems.hex_38.hex_0f.Thm_SYK_CLT_Setting_YGaussianLp_ae
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_7f.hex_05.Thm_SYK_GaussianChaos_hermiteLp_zero
public import Theorems.hex_54.hex_78.Thm_SYK_GaussianChaos_multiIndicesOfDegree_zero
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
open MeasureTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem inner_hermiteLp_zero_Y {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    ⟪hermiteLp (0 : InteractionIndex (S.N n) q → ℕ), S.YGaussianLp β n⟫_ℝ = 1 := by
  rw [MeasureTheory.L2.inner_def]
  have hH := (hermiteMulti_memLp_two (0 : InteractionIndex (S.N n) q → ℕ)).coeFn_toLp
  have hY := S.YGaussianLp_ae β n
  have hconst : (fun g : InteractionIndex (S.N n) q → ℝ =>
      hermiteMulti (0 : InteractionIndex (S.N n) q → ℕ) g) = fun _ => 1 := by
    funext g
    simp [hermiteMulti, Polynomial.hermite_zero]
  have heq : (∫ g, (S.YGaussianLp β n) g *
      (hermiteLp (0 : InteractionIndex (S.N n) q → ℕ)) g
      ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      ∫ g, S.Y β n (WithLp.toLp 2 g)
      ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
    apply integral_congr_ae
    filter_upwards [hH, hY] with g hgH hgY
    rw [show (hermiteLp (0 : InteractionIndex (S.N n) q → ℕ)) g =
      hermiteMulti 0 g from hgH, hgY]
    simp [hermiteMulti, Polynomial.hermite_zero]
  exact heq.trans (integral_Y_pi S β n)
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 0 (S.YGaussianLp β n) =
      Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ) := by
  classical
  simp only [hermiteDegreeProjection, hermiteFiniteProjection,
    multiIndicesOfDegree_zero, Finset.sum_singleton]
  rw [inner_hermiteLp_zero_Y, hermiteLp_zero]
  simp
end Setting
end SYK.CLT
