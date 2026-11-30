-- Prove2me | solution 1 for NUS.CompressionState.live_norm_uvec_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:37:40.771929+00:00
-- url     : https://prove2.me/submissions/3b97d08a-610e-414f-a216-c33cd393df3c

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_5d.hex_9d.Thm_NUS_CompressionState_live_coord_uvec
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
theorem _root_.solution (st : CompressionState S P C V) (t : Sym2 (Fin n)) :
    ∑ v : V, |st.basis.repr (Submodule.Quotient.mk (uvec t)) (Sum.inr v)| ≤ 2 := by
  classical
  simp_rw [st.live_coord_uvec]
  have hsum : ∑ v : V, (liveLabels st.blocks t).count v =
      (liveLabels st.blocks t).card := by
    exact Multiset.sum_count_eq_card (by simp)
  have hcard := liveLabels_card_le_two st.blocks t
  have habs : ∀ v : V, |((liveLabels st.blocks t).count v : ℤ)| =
      ((liveLabels st.blocks t).count v : ℤ) := by
    intro v
    exact abs_of_nonneg (by positivity)
  simp_rw [habs]
  exact_mod_cast hsum.symm ▸ hcard
end NUS.CompressionState
