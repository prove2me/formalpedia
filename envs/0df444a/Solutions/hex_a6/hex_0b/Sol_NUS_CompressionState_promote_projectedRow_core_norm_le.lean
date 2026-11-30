-- Prove2me | solution 1 for NUS.CompressionState.promote_projectedRow_core_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:05:19.364518+00:00
-- url     : https://prove2.me/submissions/c52656c1-d0f2-4e0e-a2d5-5600bc25e17a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_73.hex_4f.Thm_NUS_CompressionState_projectedRow_core_norm_le
import Theorems.hex_e1.hex_8d.Thm_NUS_CompressionState_projectedRow_live_norm_le
import Theorems.hex_37.hex_68.Thm_NUS_CompressionState_promote_core_norm_row
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (T : Finset V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : Sum C {v : V // v ∈ T},
        |(st.promote T).basis.repr (Submodule.Quotient.mk (S.rho P t))
          (Sum.inl c)| ≤ 4 * M + 4 := by
  rw [st.promote_core_norm_row T (S.rho P t)]
  apply add_le_add (st.projectedRow_core_norm_le hM t)
  calc
    ∑ v : {v : V // v ∈ T},
        |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v.1)|
      ≤ ∑ v : V,
          |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v)| := by
        calc
          _ = ∑ v ∈ T,
              |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v)| := by
                rw [← Finset.attach_eq_univ]
                exact Finset.sum_attach T (fun v =>
                  |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v)|)
          _ ≤ ∑ v ∈ (Finset.univ : Finset V),
              |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inr v)| := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
                  (fun v hv hnot => abs_nonneg _)
          _ = _ := by simp
    _ ≤ 4 := st.projectedRow_live_norm_le t
end CompressionState
end NUS
