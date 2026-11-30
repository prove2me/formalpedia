-- Prove2me | solution 1 for NUS.ForestPivotPlan.ker_forestMap_eq_span_activeRows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:57:07.012054+00:00
-- url     : https://prove2.me/submissions/c5b4a8c6-b6f8-4b0f-827f-c1821dbce556

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) :
    LinearMap.ker plan.forestMap =
      Submodule.span ℤ (Set.range plan.activeRowCoords) := by
  classical
  apply le_antisymm
  · intro z hz
    have hunit : IsUnit plan.pivotMatrix :=
      (Matrix.isUnit_iff_isUnit_det plan.pivotMatrix).mpr plan.pivotMatrix_isUnit
    let target : plan.Active → ℤ := fun u => z (Sum.inr u.1)
    obtain ⟨k, hk⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hunit) target
    let q : Sum C V → ℤ := ∑ v : plan.Active, k v • plan.activeRowCoords v
    have hqspan : q ∈ Submodule.span ℤ (Set.range plan.activeRowCoords) := by
      apply Submodule.sum_mem
      intro v hv
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self v))
    have hqker : q ∈ LinearMap.ker plan.forestMap := by
      apply Submodule.sum_mem
      intro v hv
      exact Submodule.smul_mem _ _ (plan.activeRowCoords_mem_ker v)
    have hqactive : ∀ u : plan.Active, q (Sum.inr u.1) = target u := by
      intro u
      have hku := congrFun hk u
      change (∑ v : plan.Active, k v * plan.pivotMatrix v u) = target u at hku
      change (∑ v : plan.Active, k v • plan.activeRowCoords v) (Sum.inr u.1) = target u
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, activeRowCoords,
        pivotMatrix, activeRow] using hku
    let d : Sum C V → ℤ := z - q
    have hdker : d ∈ LinearMap.ker plan.forestMap :=
      (LinearMap.ker plan.forestMap).sub_mem hz hqker
    have hdactive : ∀ u : plan.Active, d (Sum.inr u.1) = 0 := by
      intro u
      change z (Sum.inr u.1) - q (Sum.inr u.1) = 0
      rw [hqactive u]
      simp [target]
    have hd0 : d = 0 := plan.eq_zero_of_mem_ker_of_active_zero d hdker hdactive
    have hzq : z = q := sub_eq_zero.mp hd0
    rw [hzq]
    exact hqspan
  · rw [Submodule.span_le]
    rintro z ⟨v, rfl⟩
    exact plan.activeRowCoords_mem_ker v
end NUS.ForestPivotPlan
