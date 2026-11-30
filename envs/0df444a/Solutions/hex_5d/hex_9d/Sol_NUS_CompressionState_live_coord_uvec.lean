-- Prove2me | solution 1 for NUS.CompressionState.live_coord_uvec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:23:38.687786+00:00
-- url     : https://prove2.me/submissions/4971ef5d-16e2-4db9-824e-e6fa8080969e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_87.hex_11.Thm_NUS_liveLabels_mk
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V) (t : Sym2 (Fin n)) (v : V) :
    st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v) =
      ((liveLabels st.blocks t).count v : ℤ) := by
  induction t using Sym2.inductionOn with
  | hf a b =>
      rw [uvec_mk]
      rw [Submodule.Quotient.mk_add, map_add, Finsupp.add_apply]
      simp only [liveLabels_mk]
      rcases ha : st.blocks.owner a with _ | x <;>
        rcases hb : st.blocks.owner b with _ | y
      all_goals
        rw [st.live_coord a v, st.live_coord b v]
        simp [ha, hb, Multiset.count_cons,
          Multiset.count_singleton, eq_comm, add_comm]
end NUS.CompressionState
