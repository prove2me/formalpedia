-- Prove2me | solution 1 for NUS.count_pair_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:17:58.770068+00:00
-- url     : https://prove2.me/submissions/aad9c9e8-130c-471b-ab54-109851f5efb3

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
theorem _root_.solution {V : Type*} [DecidableEq V] (a b v : V) :
    (({a, b} : Multiset V).count v : ℤ) =
      (Pi.single a (1 : ℤ) : V → ℤ) v + (Pi.single b (1 : ℤ) : V → ℤ) v := by
  have hc : ({a, b} : Multiset V).count v =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rw [add_comm]
  rw [hc]
  simp only [Pi.single_apply]
  push_cast
  rfl
end NUS
