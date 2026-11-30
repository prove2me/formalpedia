-- Prove2me | solution 1 for NUS.ForestPivotPlan.contract_coreBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:06.66307+00:00
-- url     : https://prove2.me/submissions/9cb33bf9-3900-4200-bd56-c9ee057b33a5

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_df.hex_21.Thm_NUS_ForestPivotPlan_coreImage_norm_le_three_mul
import Theorems.hex_5b.hex_50.Thm_NUS_ForestPivotPlan_contract_core_coord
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
theorem _root_.solution (plan : ForestPivotPlan st R) {M : ℤ}
    (hM : st.CoreBound M) (hR : 0 ≤ R) :
    plan.contract.CoreBound (M + 3 * R) := by
  classical
  intro a
  simp_rw [plan.contract_core_coord a]
  have hcorr :
      (∑ c : C, |∑ v : V,
        st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
          plan.coreImage v c|) ≤ 3 * R := by
    cases howner : st.blocks.owner a with
    | none =>
        have hz : ∀ v : V,
            st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) = 0 := by
          intro v
          rw [st.live_coord]
          simp [howner]
        simp_rw [hz]
        simpa using (mul_nonneg (show (0 : ℤ) ≤ 3 by norm_num) hR)
    | some w =>
        have hsum : ∀ c : C,
            (∑ v : V,
              st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
                plan.coreImage v c) = plan.coreImage w c := by
          intro c
          rw [Finset.sum_eq_single w]
          · rw [st.live_coord]
            simp [howner]
          · intro v hv hvw
            rw [st.live_coord]
            simp [howner, Ne.symm hvw]
          · simp
        simp_rw [hsum]
        exact plan.coreImage_norm_le_three_mul hR w
  calc
    (∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c) +
        ∑ v : V, st.basis.repr (Submodule.Quotient.mk (Pi.single a 1))
          (Sum.inr v) * plan.coreImage v c|) ≤
        (∑ c : C,
          |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)|) +
        ∑ c : C, |∑ v : V,
          st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inr v) *
            plan.coreImage v c| := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_le_sum
              intro c hc
              exact abs_add_le _ _
    _ ≤ M + 3 * R := add_le_add (hM a) hcorr
end NUS.ForestPivotPlan
