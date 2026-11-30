-- Prove2me | solution 1 for NUS.CompressionState.pivot_live_coord_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:59:12.49205+00:00
-- url     : https://prove2.me/submissions/cf5e36bf-bd64-43ba-b8fb-6f0d24d2d224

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
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V)
    (r : Fin n → ℤ) (hr : r ∈ S.colLat P) (v : V)
    (parent : Option {u : V // u ≠ v})
    (hy : st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr v) = 1)
    (hlive : ∀ u : {u : V // u ≠ v},
      st.basis.equivFun (Submodule.Quotient.mk r) (Sum.inr u.1) =
        if parent = some u then -1 else 0)
    (q : Fin n → ℤ) (u : {u : V // u ≠ v}) :
    (st.pivot r hr v parent hy hlive).basis.repr
        (Submodule.Quotient.mk q) (Sum.inr u) =
      st.basis.repr (Submodule.Quotient.mk q) (Sum.inr u.1) -
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inr v) *
          st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) := by
  simp only [CompressionState.pivot, Module.Basis.map_repr]
  change unitElim v (st.basis.equivFun (Submodule.Quotient.mk r))
      (st.basis.equivFun (Submodule.Quotient.mk q)) (Sum.inr u) = _
  rw [unitElim_apply_right]
  rfl
end CompressionState
end NUS
