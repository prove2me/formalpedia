-- Prove2me | solution 1 for NUS.CompressionState.projectedRow_core_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:51:51.213027+00:00
-- url     : https://prove2.me/submissions/33634565-86a6-4cd3-80ca-87d5d9a00735

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_d3.hex_4c.Thm_NUS_CompressionState_core_norm_uvec_le

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (t : Sym2 (Fin n)) :
    ∑ c : C, |st.projectedRow t (Sum.inl c)| ≤ 4 * M := by
  classical
  change ∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (S.rho P t)) (Sum.inl c)| ≤ _
  rw [MinimalNUS.rho, Submodule.Quotient.mk_sub]
  calc
    ∑ c : C,
        |(st.basis.repr
            (Submodule.Quotient.mk (uvec t) -
              Submodule.Quotient.mk (uvec (P.μ t)))) (Sum.inl c)|
        ≤ ∑ c : C,
            (|st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inl c)| +
             |st.basis.repr (Submodule.Quotient.mk (uvec (P.μ t))) (Sum.inl c)|) := by
          apply Finset.sum_le_sum
          intro c hc
          rw [map_sub, Finsupp.sub_apply]
          exact abs_sub _ _
    _ = (∑ c : C, |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inl c)|) +
          ∑ c : C, |st.basis.repr (Submodule.Quotient.mk (uvec (P.μ t))) (Sum.inl c)| := by
          rw [Finset.sum_add_distrib]
    _ ≤ 2 * M + 2 * M := add_le_add (st.core_norm_uvec_le hM t)
      (st.core_norm_uvec_le hM (P.μ t))
    _ = 4 * M := by ring
end NUS.CompressionState
