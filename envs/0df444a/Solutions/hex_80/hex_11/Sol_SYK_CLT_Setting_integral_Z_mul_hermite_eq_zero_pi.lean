-- Prove2me | solution 1 for SYK.CLT.Setting.integral_Z_mul_hermite_eq_zero_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:20.750201+00:00
-- url     : https://prove2.me/submissions/6956f70f-5ad6-4f8d-b809-5b3179caa69f

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_be.hex_dd.Thm_SYK_CLT_Setting_Z_sign_gauge
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_c1.hex_0a.Thm_SYK_GaussianChaos_integral_gaussianCouplings_sign
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_f7.hex_30.Thm_SYK_hermiteMulti_vertex_flip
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
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (hα : IsOddMultiIndex α) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) = 0 := by
  classical
  have hex : ∃ x : Fin (S.N n),
      Odd (∑ I with x ∈ I.1, α I) := by
    by_contra h
    push Not at h
    exact hα fun x => Nat.not_odd_iff_even.mp (h x)
  obtain ⟨x, hx⟩ := hex
  let s : Fin (S.N n) → ℝ := fun y => if y = x then -1 else 1
  let c : InteractionIndex (S.N n) q → ℝ := fun I => if x ∈ I.1 then -1 else 1
  have hs : ∀ y, s y = 1 ∨ s y = -1 := fun y => by
    by_cases h : y = x <;> simp [s, h]
  have hc : ∀ I, c I = 1 ∨ c I = -1 := fun I => by
    by_cases h : x ∈ I.1 <;> simp [c, h]
  have hsc : ∀ I, signCharacter s I = c I := fun I => by
    simp only [signCharacter, s, c]
    rw [Finset.prod_ite_eq']
  have hZ : ∀ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 fun I => c I * g I) =
        S.Z β n (WithLp.toLp 2 g) := fun g => by
    simpa only [hsc] using S.Z_sign_gauge β n (WithLp.toLp 2 g) s hs
  have hH : ∀ g : InteractionIndex (S.N n) q → ℝ,
      hermiteMulti α (fun I => c I * g I) = -hermiteMulti α g :=
    fun g => hermiteMulti_vertex_flip α x hx g
  have key := integral_gaussianCouplings_sign c hc
    (fun g => S.Z β n (WithLp.toLp 2 g) * hermiteMulti α g)
  simp only [hZ, hH, mul_neg, integral_neg] at key
  linear_combination -key / 2
end Setting
end SYK.CLT
