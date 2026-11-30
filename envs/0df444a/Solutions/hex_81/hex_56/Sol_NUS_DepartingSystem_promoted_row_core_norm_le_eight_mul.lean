-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_row_core_norm_le_eight_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:32:29.464744+00:00
-- url     : https://prove2.me/submissions/40c2bc52-11f2-461a-b778-47c10b1cff02

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_31.hex_eb.Thm_NUS_CompressionState_promote_projectedRow_core_norm_le_eight_mul

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (T : Finset V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M) :
    ∑ c : Sum C {v : V // v ∈ T},
      |(st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)|
        ≤ 8 * M := by
  exact st.promote_projectedRow_core_norm_le_eight_mul T hM hM1 (D.t e)
end NUS.DepartingSystem
