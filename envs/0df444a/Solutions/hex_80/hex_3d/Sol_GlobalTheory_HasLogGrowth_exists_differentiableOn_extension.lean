-- Prove2me | solution 1 for GlobalTheory.HasLogGrowth.exists_differentiableOn_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:29.616073+00:00
-- url     : https://prove2.me/submissions/62a0b9cc-6ea7-4ce2-85ce-5f4f7ec533fc

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_b1.hex_54.Thm_GlobalTheory_HasLogGrowth_tendsto_prod_mul
import Theorems.hex_0b.hex_2b.Thm_GlobalTheory_HasLogGrowth_exists_extension_of_prod_mul
import Theorems.hex_04.hex_a3.Thm_GlobalTheory_isClosed_coordDivisor
import Theorems.hex_a2.hex_4a.Thm_GlobalTheory_mem_coordDivisor_iff_prod_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
namespace GlobalTheory
namespace HasLogGrowth
theorem _root_.solution {ι : Type*} [Fintype ι]
    {S : Finset ι} {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (U \ coordDivisor S id)) (hg : HasLogGrowth S id U f) :
    ∃ f' : (ι → ℂ) → ℂ, DifferentiableOn ℂ f' U ∧ Set.EqOn f' f (U \ coordDivisor S id) := by
  classical
  have hBc : IsClosed (coordDivisor S (id : (ι → ℂ) → ι → ℂ)) :=
    isClosed_coordDivisor S fun j _ => continuous_apply j
  obtain ⟨P, hP⟩ : ∃ P : (ι → ℂ) → ℂ, P = fun z => ∏ j ∈ S, z j := ⟨_, rfl⟩
  have hPd : ∀ z, DifferentiableAt ℂ P z := by
    intro z; rw [hP]; fun_prop
  have hh : DifferentiableOn ℂ (fun z => P z * (P z * f z)) U := by
    intro p hp
    by_cases hpB : p ∈ coordDivisor S id
    · have hP0 : P p = 0 := by rw [hP]; exact mem_coordDivisor_iff_prod_eq_zero.mp hpB
      have ht := hg.tendsto_prod_mul hU hp hpB fun j _ => (continuous_apply j).continuousAt
      have ho : Asymptotics.IsLittleO (nhds p) (fun z => P z * f z) (fun _ => (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff, hP]; exact ht
      have hfd : HasFDerivAt (fun z => P z * (P z * f z)) (0 : (ι → ℂ) →L[ℂ] ℂ) p := by
        rw [hasFDerivAt_iff_isLittleO]
        refine Asymptotics.isLittleO_norm_right.mp ?_
        refine ((hPd p).isBigO_sub.norm_right.mul_isLittleO ho).congr (fun z => ?_)
          (fun z => mul_one _)
        simp [hP0]
      exact hfd.differentiableAt.differentiableWithinAt
    · have hpUB : U \ coordDivisor S id ∈ nhds p := (hU.sdiff hBc).mem_nhds ⟨hp, hpB⟩
      have hfd : DifferentiableAt ℂ f p := hf.differentiableAt hpUB
      exact ((hPd p).mul ((hPd p).mul hfd)).differentiableWithinAt
  have hl : ∀ j ∈ S.toList ++ S.toList, j ∈ S := fun j hj => by simpa using hj
  refine hg.exists_extension_of_prod_mul hU (S.toList ++ S.toList) hl _ hh fun z _ _ => ?_
  rw [List.map_append, List.prod_append, Finset.prod_map_toList]
  simp only [hP]
  ring
end HasLogGrowth
end GlobalTheory
