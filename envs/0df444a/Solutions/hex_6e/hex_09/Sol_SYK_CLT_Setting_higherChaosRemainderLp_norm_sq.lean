-- Prove2me | solution 1 for SYK.CLT.Setting.higherChaosRemainderLp_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:10.997426+00:00
-- url     : https://prove2.me/submissions/65d6cdab-b52c-4270-8c5d-93d115c04dd0

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_4c.hex_83.Thm_SYK_GaussianChaos_hasSum_hermiteDegreeProjection_unconditional
public import Theorems.hex_05.hex_2f.Thm_SYK_GaussianChaos_inner_hermiteDegreeProjection_eq_zero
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
private theorem norm_sum_range_sq_of_pairwise_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (m : ℕ) :
    ‖∑ k ∈ Finset.range m, v k‖ ^ 2 =
      ∑ k ∈ Finset.range m, ‖v k‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Finset.sum_range_succ]
      have hinner : ⟪∑ k ∈ Finset.range m, v k, v m⟫_ℝ = 0 := by
        rw [sum_inner]
        apply Finset.sum_eq_zero
        intro k hk
        exact horth k m (by exact ne_of_lt (Finset.mem_range.mp hk))
      rw [norm_add_sq_real, hinner, mul_zero, add_zero, ih]
private theorem norm_sq_eq_tsum_of_pairwise_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (z : E) (hz : HasSum v z) :
    ‖z‖ ^ 2 = ∑' k : ℕ, ‖v k‖ ^ 2 := by
  have hpartial : Tendsto (fun m => ‖∑ k ∈ Finset.range m, v k‖ ^ 2)
      atTop (𝓝 (‖z‖ ^ 2)) := (hz.tendsto_sum_nat.norm).pow 2
  have hreal : Tendsto (fun m => ∑ k ∈ Finset.range m, ‖v k‖ ^ 2)
      atTop (𝓝 (‖z‖ ^ 2)) := by
    simpa only [norm_sum_range_sq_of_pairwise_orthogonal v horth] using hpartial
  have hsum : HasSum (fun k : ℕ => ‖v k‖ ^ 2) (‖z‖ ^ 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _) _).2 hreal
  exact hsum.tsum_eq.symm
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
theorem _root_.solution {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    ‖S.higherChaosRemainderLp β n‖ ^ 2 =
      ∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2 := by
  let f := S.YGaussianLp β n
  let v : ℕ → Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) :=
    fun k => hermiteDegreeProjection (k + 3) f
  have horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    exact inner_hermiteDegreeProjection_eq_zero (i + 3) (j + 3)
      (by omega) f f
  have hsum : HasSum v (S.higherChaosRemainderLp β n) := by
    exact (hasSum_nat_add_iff' 3).mpr (hasSum_hermiteDegreeProjection_unconditional f)
  exact norm_sq_eq_tsum_of_pairwise_orthogonal v horth _ hsum
end Setting
end SYK.CLT
