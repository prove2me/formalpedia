-- Prove2me | solution 1 for NUS.CompressionState.coreBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:19:49.973538+00:00
-- url     : https://prove2.me/submissions/67f4a5c5-3b5b-46f1-830d-6df5089d2965

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) : 0 ≤ M := by
  classical
  let a : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩
  exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hM a)
end NUS.CompressionState
