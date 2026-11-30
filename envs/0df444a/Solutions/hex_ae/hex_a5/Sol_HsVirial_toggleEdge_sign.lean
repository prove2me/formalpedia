-- Prove2me | solution 1 for HsVirial.toggleEdge_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:18.458651+00:00
-- url     : https://prove2.me/submissions/d12ac987-d8c3-4797-ac97-6dc71d2b4c42

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_60.hex_e6.Thm_HsVirial_matroidParitySign_succ

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
omit [Fintype α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {A : Finset α} {e : α} :
    matroidParitySign (toggleEdge A e).card =
      -matroidParitySign A.card := by
  by_cases h : e ∈ A
  · rw [show toggleEdge A e = A.erase e by simp [toggleEdge, h]]
    rw [← Finset.card_erase_add_one h, matroidParitySign_succ]
    simp
  · have hcard : (toggleEdge A e).card = A.card + 1 := by
      simp [toggleEdge, h]
    rw [hcard, matroidParitySign_succ]
end HsVirial
