-- Prove2me | solution 1 for NUS.CompressionState.pivot_repr_eq_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:43:19.021048+00:00
-- url     : https://prove2.me/submissions/2117f9bc-42f1-4479-86a8-7e2fdbdb3bd4

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_78.hex_46.Thm_NUS_CompressionState_pivot_core_coord_row
import Theorems.hex_99.hex_d8.Thm_NUS_CompressionState_pivot_live_coord_row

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
    (q : Fin n → ℤ)
    (hqv : st.basis.repr (Submodule.Quotient.mk q) (Sum.inr v) = 0) :
    (∀ c : C, (st.pivot r hr v parent hy hlive).basis.repr
      (Submodule.Quotient.mk q) (Sum.inl c) =
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inl c)) ∧
    ∀ u : {u : V // u ≠ v},
      (st.pivot r hr v parent hy hlive).basis.repr
        (Submodule.Quotient.mk q) (Sum.inr u) =
        st.basis.repr (Submodule.Quotient.mk q) (Sum.inr u.1) := by
  constructor
  · intro c
    rw [st.pivot_core_coord_row r hr v parent hy hlive q c, hqv, zero_mul, sub_zero]
  · intro u
    rw [st.pivot_live_coord_row r hr v parent hy hlive q u, hqv, zero_mul, sub_zero]
end CompressionState
end NUS
