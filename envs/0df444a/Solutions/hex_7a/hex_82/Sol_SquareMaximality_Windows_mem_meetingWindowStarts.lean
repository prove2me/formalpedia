-- Prove2me | solution 1 for SquareMaximality.Windows.mem_meetingWindowStarts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:11.329899+00:00
-- url     : https://prove2.me/submissions/620616cd-9f82-4acb-8b9f-a123eb913eaf

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L p t : ℕ} {B : Finset ℕ} :
    t ∈ meetingWindowStarts L p B ↔
      t + p ≤ L ∧ ∃ x ∈ B, t ≤ x ∧ x ≤ t + p := by
  simp only [meetingWindowStarts, Finset.mem_filter, mem_validWindowStarts]
  constructor
  · rintro ⟨ht, hne⟩
    rcases hne with ⟨x, hx⟩
    have hx' := Finset.mem_inter.mp hx
    exact ⟨ht, x, hx'.2, (mem_window.mp hx'.1).1, (mem_window.mp hx'.1).2⟩
  · rintro ⟨ht, x, hxB, htx, hxp⟩
    refine ⟨ht, ⟨x, Finset.mem_inter.mpr ⟨?_, hxB⟩⟩⟩
    exact mem_window.mpr ⟨htx, hxp⟩
end SquareMaximality.Windows
