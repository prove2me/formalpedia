-- Prove2me | solution 1 for SYK.CLT.Setting.Y_secondChaos_eq_integral_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:45.91182+00:00
-- url     : https://prove2.me/submissions/8a3595c6-7897-497d-9a52-35d243f9fc55

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Theorems.hex_88.hex_47.Thm_SYK_CLT_hermiteFactorial_single_two
public import Theorems.hex_46.hex_0a.Thm_SYK_CLT_hermiteMulti_single_two
public import Theorems.hex_38.hex_0f.Thm_SYK_CLT_Setting_YGaussianLp_ae
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_21.hex_4c.Thm_SYK_CLT_Setting_inner_offDiagonal_secondChaos_eq_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_0d.hex_2d.Thm_SYK_CLT_multiIndex_degree_two_cases
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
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
private theorem diagonalMultiIndices_eq_image (ι : Type*) [Fintype ι] [DecidableEq ι] :
    diagonalMultiIndices ι = (Finset.univ : Finset ι).image (fun I => Pi.single I 2) := by
  classical
  ext α
  constructor
  · intro hα
    obtain ⟨I, rfl⟩ := (Finset.mem_filter.mp hα).2
    simp
  · intro hα
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hα
    apply Finset.mem_filter.mpr
    constructor
    · exact (mem_multiIndicesOfDegree 2 _).mpr (by simp)
    · exact ⟨I, rfl⟩
private theorem Setting.inner_single_two_Y_eq_integral {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I : InteractionIndex (S.N n) q) :
    ⟪hermiteLp (Pi.single I 2), S.YGaussianLp β n⟫_ℝ =
      ∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
  rw [MeasureTheory.L2.inner_def]
  have hH := (hermiteMulti_memLp_two (Pi.single I 2)).coeFn_toLp
  have hY := S.YGaussianLp_ae β n
  apply integral_congr_ae
  filter_upwards [hH, hY] with g hgH hgY
  change (S.YGaussianLp β n) g * (hermiteLp (Pi.single I 2)) g = _
  rw [show (hermiteLp (Pi.single I 2)) g = hermiteMulti (Pi.single I 2) g from hgH,
    hgY, hermiteMulti_single_two]
private theorem Setting.Y_secondChaos_eq_diagonal {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      hermiteFiniteProjection (diagonalMultiIndices (InteractionIndex (S.N n) q))
        (S.YGaussianLp β n) := by
  classical
  unfold hermiteDegreeProjection hermiteFiniteProjection diagonalMultiIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α hα
  by_cases hdiag : ∃ I, α = Pi.single I 2
  · simp [hdiag]
  · have hdegree := (mem_multiIndicesOfDegree 2 α).mp hα
    obtain hdiag' | ⟨I, J, hIJ, hpair⟩ := multiIndex_degree_two_cases α hdegree
    · exact absurd hdiag' hdiag
    · subst α
      simp [hdiag, S.inner_offDiagonal_secondChaos_eq_zero β n I J hIJ]
private theorem Setting.Y_secondChaos_eq_sum_diagonal {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      ∑ I : InteractionIndex (S.N n) q,
        (⟪hermiteLp (Pi.single I 2), S.YGaussianLp β n⟫_ℝ /
          ∏ J : InteractionIndex (S.N n) q,
            (((Pi.single I 2 : InteractionIndex (S.N n) q → ℕ) J).factorial : ℝ)) •
          hermiteLp (Pi.single I 2) := by
  classical
  rw [S.Y_secondChaos_eq_diagonal, diagonalMultiIndices_eq_image]
  unfold hermiteFiniteProjection
  rw [Finset.sum_image]
  intro I _ J _ hIJ
  by_contra hne
  have h := congrFun hIJ I
  simp [hne] at h
private theorem Setting.Y_secondChaos_eq_half_sum {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      ∑ I : InteractionIndex (S.N n) q,
        (⟪hermiteLp (Pi.single I 2), S.YGaussianLp β n⟫_ℝ / 2) •
          hermiteLp (Pi.single I 2) := by
  simpa only [hermiteFactorial_single_two] using S.Y_secondChaos_eq_sum_diagonal β n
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
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 2 (S.YGaussianLp β n) =
      ∑ I : InteractionIndex (S.N n) q,
        ((∫ g : InteractionIndex (S.N n) q → ℝ,
            S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
              ∂gaussianCouplings (InteractionIndex (S.N n) q)) / 2) •
          hermiteLp (Pi.single I 2) := by
  simpa only [S.inner_single_two_Y_eq_integral] using S.Y_secondChaos_eq_half_sum β n
end Setting
end SYK.CLT
