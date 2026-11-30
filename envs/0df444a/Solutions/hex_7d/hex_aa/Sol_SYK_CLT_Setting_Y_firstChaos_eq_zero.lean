-- Prove2me | solution 1 for SYK.CLT.Setting.Y_firstChaos_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:19.436339+00:00
-- url     : https://prove2.me/submissions/31e1bf0f-c1e6-4c26-b980-a0db3def8586

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_ad.hex_6f.Thm_SYK_CLT_Setting_inner_hermiteLp_ZGaussianLp_eq_zero
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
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
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem multiIndex_eq_single_of_degree_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (hdegree : ∑ I, α I = 1) :
    ∃ I, α = Pi.single I 1 := by
  classical
  let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  have hd : d.sum (fun _ n => n) = 1 := by
    calc
      d.sum (fun _ n => n) = ∑ I, d I := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      _ = ∑ I, α I := by simp [d]
      _ = 1 := hdegree
  obtain ⟨I, hI⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  refine ⟨I, ?_⟩
  funext J
  have h := congrArg (fun e : ι →₀ ℕ => e J) hI
  simpa [d, Finsupp.single_apply, Pi.single_apply, eq_comm] using h
private theorem odd_multiIndex_of_degree_one {N q : ℕ} (hq : 0 < q)
    (α : InteractionIndex N q → ℕ) (hdegree : ∑ I, α I = 1) :
    IsOddMultiIndex α := by
  classical
  obtain ⟨I, hαI⟩ := multiIndex_eq_single_of_degree_one α hdegree
  obtain ⟨x, hx⟩ : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; exact hq)
  intro heven
  have hsum : (∑ J with x ∈ J.1, α J) = 1 := by
    simp [hαI, hx]
  have := heven x
  simp [hsum] at this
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
    hermiteDegreeProjection 1 (S.YGaussianLp β n) = 0 := by
  classical
  unfold hermiteDegreeProjection hermiteFiniteProjection Setting.YGaussianLp
  apply Finset.sum_eq_zero
  intro α hα
  have hdegree := (mem_multiIndicesOfDegree 1 α).mp hα
  have hodd := odd_multiIndex_of_degree_one
    (lt_of_lt_of_le (by decide : 0 < 4) S.q_ge_four) α hdegree
  simp [inner_smul_right, S.inner_hermiteLp_ZGaussianLp_eq_zero β n α hodd]
end Setting
end SYK.CLT
