-- Prove2me | solution 1 for NUS.eq_of_mem_loseSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:11:03.71319+00:00
-- url     : https://prove2.me/submissions/bea5d53c-5b28-4d7b-ae62-42f27f199e2a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution {R : Finset (Configuration V)} {σ ω : V → Bool} {u v w : V}
    (hv : v ∈ loseSet R σ ω u) (hw : w ∈ covSet R v) (hww : ω w = true) : w = u := by
  rw [loseSet, Finset.mem_sdiff] at hv
  by_contra hne
  apply hv.2
  exact mem_coveredSet.mpr ⟨(mem_coveredSet.mp hv.1).1, w, hw,
    by rwa [Function.update_of_ne hne]⟩
end NUS
