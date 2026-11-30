-- Prove2me | solution 1 for NRR.TopBottomSeparator.exists_mem_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:53.360807+00:00
-- url     : https://prove2.me/submissions/a939332a-ee86-42e3-8743-a0af57092f99

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Theorems.hex_3c.hex_be.Thm_NRR_connected_univ_not_open_separation
import Theorems.hex_43.hex_c0.Thm_NRR_SignedInterval_continuous_vertical
import Theorems.hex_11.hex_5c.Thm_NRR_TopBottomSeparator_bottom_mem_lower
import Theorems.hex_60.hex_2f.Thm_NRR_TopBottomSeparator_mem_lower_or_upper_of_not_mem
import Theorems.hex_63.hex_7a.Thm_NRR_TopBottomSeparator_top_mem_upper


set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    ∃ y : SignedInterval, (x, y) ∈ S.carrier := by
  by_contra h
  push Not at h
  -- Pull the two regions back along the vertical embedding.
  set v : SignedInterval → X × SignedInterval := SignedInterval.vertical X x with hv
  set L : Set SignedInterval := v ⁻¹' S.lower with hLdef
  set U : Set SignedInterval := v ⁻¹' S.upper with hUdef
  have hcont : Continuous v := SignedInterval.continuous_vertical x
  have hLopen : IsOpen L := S.isOpen_lower.preimage hcont
  have hUopen : IsOpen U := S.isOpen_upper.preimage hcont
  have hdisj : Disjoint L U := by
    rw [Set.disjoint_left]
    intro y hyL hyU
    exact S.disjoint_lower_upper.le_bot ⟨hyL, hyU⟩
  have hcover : L ∪ U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hnot : (x, y) ∉ S.carrier := h y
    have := S.mem_lower_or_upper_of_not_mem hnot
    rcases this with hlow | hup
    · exact Or.inl hlow
    · exact Or.inr hup
  have hl : SignedInterval.left ∈ L := S.bottom_mem_lower x
  have hu : SignedInterval.right ∈ U := S.top_mem_upper x
  exact connected_univ_not_open_separation hLopen hUopen hdisj hcover hl hu
end NRR.TopBottomSeparator
