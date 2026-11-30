-- Prove2me | solution 1 for NUS.CompressionState.exists_unitGraph_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:49:37.191178+00:00
-- url     : https://prove2.me/submissions/d2efc55c-90fd-4caa-a439-1ac7b7dcfebc

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_b1.hex_32.Thm_NUS_CompressionState_unitGraph_adj_of_row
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
    (st : CompressionState S P C V) {R : ℤ} (r : Fin n → ℤ)
    (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u))) :
    ∃ x y : Option V, (st.unitGraph R).Adj x y := by
  rcases hu with ⟨a, ha⟩ | ⟨a, b, hab, habr⟩ | ⟨a, ha⟩ | ⟨a, b, hab, habr⟩
  · exact ⟨none, some a, st.unitGraph_adj_of_row hr hR (by simp)
      (by simpa [CompressionState.IsEdgeRow] using ha)⟩
  · exact ⟨some a, some b, st.unitGraph_adj_of_row hr hR (by simp [hab])
      (by simpa [CompressionState.IsEdgeRow] using habr)⟩
  · exact ⟨some a, none, st.unitGraph_adj_of_row hr hR (by simp)
      (by simpa [CompressionState.IsEdgeRow] using ha)⟩
  · exact ⟨some b, some a, st.unitGraph_adj_of_row hr hR
      (by
        intro hba
        exact (Ne.symm hab) (Option.some.inj hba))
      (by
        change (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)) =
          Pi.single b 1 - Pi.single a 1
        rw [habr]
        ext u
        simp only [Pi.neg_apply, Pi.sub_apply]
        ring)⟩
end CompressionState
end NUS
