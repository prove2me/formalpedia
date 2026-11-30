-- Prove2me | solution 1 for SYK.CLT.Setting.integral_Y_mul_sq_sub_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:08.569815+00:00
-- url     : https://prove2.me/submissions/c148a08b-1bca-4d30-b762-5738bf6fa2c5

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_da.hex_07.Thm_SYK_CLT_Setting_Z_swap
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_d5.hex_ca.Thm_SYK_GaussianChaos_integral_gaussianCouplings_signed_perm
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
private theorem Setting.integral_Y_mul_sq_sub_one_swap {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (i j : Fin (S.N n)) (hij : i ≠ j)
    (I : InteractionIndex (S.N n) q) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
    ∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) *
        (g (MajoranaSystem.swapInteractionIndex i j I) ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q) := by
  obtain ⟨c, hc, hZ⟩ := S.Z_swap β n i j hij
  have hY (g : InteractionIndex (S.N n) q → ℝ) :
      S.Y β n (WithLp.toLp 2 fun J => c J * g (MajoranaSystem.swapInteractionIndex i j J)) =
        S.Y β n (WithLp.toLp 2 g) := by
    unfold Setting.Y
    rw [hZ]
  have hsq (x : ℝ) : (c I * x) ^ 2 = x ^ 2 := by
    rcases hc I with h | h <;> simp [h]
  have h := integral_gaussianCouplings_signed_perm
    (MajoranaSystem.swapInteractionEquiv i j) c hc
    (fun g => S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1))
  simpa only [MajoranaSystem.swapInteractionEquiv, Equiv.coe_fn_mk, hY, hsq] using h.symm
private theorem interaction_function_constant_of_swap {N q : ℕ}
    (f : InteractionIndex N q → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ I,
      f I = f (MajoranaSystem.swapInteractionIndex i j I))
    (I J : InteractionIndex N q) : f I = f J := by
  classical
  let act (e : Equiv.Perm (Fin N)) (K : InteractionIndex N q) : InteractionIndex N q :=
    ⟨K.1.image e, by rw [Finset.card_image_of_injective _ e.injective, K.2]⟩
  have hinv (e : Equiv.Perm (Fin N)) : ∀ K, f K = f (act e K) := by
    induction e using Equiv.Perm.swap_induction_on with
    | one =>
      intro K
      congr 1
      apply Subtype.ext
      simp [act]
    | swap_mul e i j hij he =>
      intro K
      rw [he K, hf i j hij (act e K)]
      congr 1
      apply Subtype.ext
      simp [act, MajoranaSystem.swapInteractionIndex, Finset.image_image,
        Function.comp_def]
  let e : {x // x ∈ I.1} ≃ {x // x ∈ J.1} :=
    Fintype.equivOfCardEq (by simp [I.2, J.2])
  have himage : act e.extendSubtype I = J := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact e.extendSubtype_mem y hy
    · rw [(act e.extendSubtype I).2, J.2]
  simpa only [himage] using hinv e.extendSubtype I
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
    (β : ℝ) (n : ℕ) (I J : InteractionIndex (S.N n) q) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
    ∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Y β n (WithLp.toLp 2 g) * (g J ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q) :=
  interaction_function_constant_of_swap _
    (fun i j hij K => S.integral_Y_mul_sq_sub_one_swap β n i j hij K) I J
end Setting
end SYK.CLT
