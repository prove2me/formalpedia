-- Prove2me | solution 1 for SquareMaximality.Windows.intervalComponent_injective_on_internal_starts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:56.094828+00:00
-- url     : https://prove2.me/submissions/ef98de6e-85e7-4404-84cd-fe2293ff2ec8

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_ec.hex_2b.Thm_SquareMaximality_Windows_intervalComponent_contains_start
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution (L : ℕ) (B : Finset ℕ) :
    Set.InjOn (intervalComponent L B) (internalRunStarts L B) := by
  intro a ha b hb hab
  change a ∈ internalRunStarts L B at ha
  change b ∈ internalRunStarts L B at hb
  rw [mem_internalRunStarts] at ha hb
  have haa : a ∈ intervalComponent L B a :=
    intervalComponent_contains_start ha.1 ha.2.2.1
  have hbb : b ∈ intervalComponent L B b :=
    intervalComponent_contains_start hb.1 hb.2.2.1
  have hba : b ≤ a := (mem_intervalComponent.mp (hab ▸ haa)).1
  have hab' : a ≤ b := (mem_intervalComponent.mp (hab.symm ▸ hbb)).1
  omega
end SquareMaximality.Windows
