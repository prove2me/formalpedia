-- Prove2me | solution 1 for NUS.DepartingSystem.isolated_proper_type_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:20.760187+00:00
-- url     : https://prove2.me/submissions/e7cc9cbf-2cf6-4f9d-b9cc-9bd777dd66dd

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_51.hex_22.Thm_NUS_DepartingSystem_unitGraph_adj_of_same_type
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
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) :
    Set.InjOn (fun j : OtherLabel i => D.liveType (anchorPair i j))
      {j | j ∈ D.properLabels i ∧ j.1 ∈ st.isolatedLive (8 * M)} := by
  intro j hj k hk htype
  apply Subtype.ext
  by_contra hjk
  have hadj := D.unitGraph_adj_of_same_type st hM (anchorPair i j) (anchorPair i k)
    rfl htype hjk
  have hkiso : ∀ w, ¬(st.unitGraph (8 * M)).Adj (some k.1) w := by
    simpa [CompressionState.isolatedLive] using hk.2
  exact hkiso (some j.1) hadj.symm
end DepartingSystem
end NUS
